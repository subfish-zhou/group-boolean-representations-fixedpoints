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

    def test_changed_baseline_is_rejected(self):
        self.put('Lean/Foo.lean', '-- changed\n')
        self.put('verification/baseline/source-pins.json', '{"Lean/Foo.lean":"not-a-valid-hash"}')
        self.assertTrue(any(x['rule'] == 'baseline-source-mismatch' for x in check_baseline(self.root)))


if __name__ == '__main__':
    unittest.main()
