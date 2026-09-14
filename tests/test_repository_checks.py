import tempfile
import unittest
from pathlib import Path
from scripts.validate_repository import inspect_files, check_baseline


class RepositoryChecks(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)

    def put(self, name, text):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        return path

    def test_valid_relative_link(self):
        self.put('proof.md', '# Proof\n')
        self.put('README.md', '[proof](proof.md)\n')
        self.assertEqual(inspect_files(self.root, ['README.md', 'proof.md']), [])

    def test_missing_link_is_rejected(self):
        self.put('README.md', '[proof](missing.md)\n')
        self.assertTrue(any(x['rule'] == 'missing-link' for x in inspect_files(self.root, ['README.md'])))

    def test_private_key_is_rejected_without_value_in_report(self):
        secret = '-----BEGIN ' + 'PRIVATE KEY-----'
        self.put('notes.md', secret)
        result = inspect_files(self.root, ['notes.md'])
        self.assertTrue(any(x['rule'] == 'secret-private-key' for x in result))
        self.assertNotIn(secret, repr(result))

    def test_cache_file_is_rejected(self):
        self.put('Lean/.lake/build/private.olean', 'fixture')
        self.assertTrue(any(x['rule'] == 'generated-file' for x in inspect_files(self.root, ['Lean/.lake/build/private.olean'])))

    def test_link_escape_is_rejected(self):
        self.put('README.md', '[old](../old-proof.md)\n')
        self.assertTrue(any(x['rule'] == 'escaping-link' for x in inspect_files(self.root, ['README.md'])))

    def test_existing_but_unlisted_link_is_rejected(self):
        self.put('proof.md', '# Only local, not part of the snapshot\n')
        self.put('README.md', '[proof](proof.md)\n')
        self.assertTrue(any(x['rule'] == 'unlisted-link-target' for x in inspect_files(self.root, ['README.md'])))

    def test_missing_image_is_rejected(self):
        self.put('README.md', '![diagram](missing.png)\n')
        self.assertTrue(any(x['rule'] == 'missing-link' for x in inspect_files(self.root, ['README.md'])))

    def test_tex_math_is_not_a_markdown_link(self):
        self.put('README.md', '\\[\n|Q|-[Q:L]=[Q:L](|L|-1).\n\\]\n')
        self.assertEqual(inspect_files(self.root, ['README.md']), [])

    def test_real_link_after_math_is_still_checked(self):
        self.put('README.md', '\\[\n[Q:L](|L|-1)\n\\]\n[proof](missing.md)\n')
        findings = inspect_files(self.root, ['README.md'])
        self.assertEqual([x.get('target') for x in findings if x['rule'] == 'missing-link'], ['missing.md'])

    def binary_fixture(self, reviewed):
        import hashlib
        import json
        import lzma
        data = lzma.compress(b'owned binary test fixture')
        path = self.root / 'payload.xz'
        path.write_bytes(data)
        paths = ['payload.xz']
        if reviewed:
            review = 'provenance/REVIEWED_BINARY_PAYLOADS.json'
            self.put(review, json.dumps({'files': {'payload.xz': {'sha256': hashlib.sha256(data).hexdigest()}}}))
            paths.append(review)
        return path, paths

    def test_unreviewed_binary_is_rejected(self):
        _, paths = self.binary_fixture(False)
        self.assertTrue(any(x['rule'] == 'binary-file-review-required' for x in inspect_files(self.root, paths)))

    def test_exact_reviewed_binary_is_accepted(self):
        _, paths = self.binary_fixture(True)
        self.assertEqual(inspect_files(self.root, paths), [])

    def test_changed_reviewed_binary_is_rejected(self):
        path, paths = self.binary_fixture(True)
        path.write_bytes(path.read_bytes() + b'changed')
        self.assertTrue(any(x['rule'] == 'reviewed-binary-hash-mismatch' for x in inspect_files(self.root, paths)))

    def test_changed_baseline_is_rejected(self):
        self.put('Lean/Foo.lean', '-- changed\n')
        self.put('verification/baseline/source-pins.json', '{"Lean/Foo.lean":"not-a-valid-hash"}')
        self.assertTrue(any(x['rule'] == 'baseline-source-mismatch' for x in check_baseline(self.root)))


if __name__ == '__main__':
    unittest.main()
