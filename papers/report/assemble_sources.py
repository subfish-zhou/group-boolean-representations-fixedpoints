#!/usr/bin/env python3
"""Build report navigation from repository-local, hash-bound source indexes."""
from pathlib import Path
import hashlib
import json
import re

OUT = Path(__file__).resolve().parent
ROOT = OUT.parents[1]
DATA = OUT / 'data'
routes = json.loads((DATA / 'routes.json').read_text())
notes = json.loads((DATA / 'notes.json').read_text())
claims = json.loads((DATA / 'claims.json').read_text())
extras = json.loads((DATA / 'extra-findings.json').read_text())
assert len(routes) == 28 and len({x['id'] for x in routes}) == 28
assert len(notes) == 23 and len({x['sha256'] for x in notes}) == 23
assert len(claims) == 45 and len({x['owning_declaration'] for x in claims}) == 45
special = {'\\': r'\textbackslash{}', '&': r'\&', '%': r'\%', '$': r'\$', '#': r'\#', '_': r'\_', '{': r'\{', '}': r'\}', '~': r'\textasciitilde{}', '^': r'\textasciicircum{}'}
math = {'Ω': r'\Omega', 'Γ': r'\Gamma', 'σ': r'\sigma', 'τ': r'\tau', 'η': r'\eta', '∅': r'\varnothing', '≤': r'\leq', '≥': r'\geq', '≠': r'\ne', '→': r'\to', '↔': r'\leftrightarrow', '⇒': r'\Rightarrow', '∀': r'\forall', '∃': r'\exists', '∈': r'\in', '∩': r'\cap', '∪': r'\cup', '⊔': r'\sqcup', '∨': r'\vee', '△': r'\triangle', '−': '-', '⁻': r'{}^{-}', '²': r'{}^2', '₀': r'{}_0', '₁': r'{}_1', '₂': r'{}_2', '₅': r'{}_5', '◁': r'\lhd', '⊆': r'\subseteq', '×': r'\times', '⁺': r'{}^{+}', '⋊': r'\rtimes', '𝒯': r'\mathcal{T}'}
def tex(value):
    return ''.join(r'\ensuremath{' + math[c] + '}' if c in math else special.get(c, c) for c in str(value))
def path(value):
    return r'\path{' + str(value) + '}'
def heading(value):
    plain = ''.join(special.get(c, c) for c in str(value))
    return r'\texorpdfstring{' + tex(value) + '}{' + plain + '}'

lines = []
for row in routes:
    lines += [r'\section{' + row['id'] + '：' + heading(row['title']) + '}', r'\label{route:' + row['id'] + '}']
    for title, key in [('目标', 'original_goal'), ('构造', 'construction'), ('实际所得', 'established_claims'), ('明确前提', 'explicit_premises'), ('首个未证步骤', 'first_unproved_step'), ('结案层级', 'classification')]:
        lines.append(r'\paragraph{' + title + '} ' + tex(row[key]))
    lines += [r'{\small 完整研究锚点按本机制编号连接到仓库 ' + path('research/SOURCES.md') + '；研究史与失败边界见 ' + path('research/HISTORY.md') + '。}', '']
(OUT / 'chapters/06-routes-generated.tex').write_text('\n'.join(lines) + '\n')

lines = [r'\chapter{二十三份完整后续原稿}', r'\label{app:notes}', '以下原稿全文保存在仓库的 ' + path('research/notes/') + '，不是只保留摘要。原文中的历史状态不自动成为本次数学判定；本报告和仓库状态页分列纸面结果、Lean结果及开放问题。']
for row in notes:
    source = (ROOT / row['path']).resolve()
    assert source.is_relative_to(ROOT.resolve())
    assert hashlib.sha256(source.read_bytes()).hexdigest() == row['sha256'], row['id']
    lines += [r'\section{' + row['id'] + '：' + heading(row['title']) + '}', r'\label{note:' + row['id'] + '}', '实际所得：' + tex(row['main_results']) + '。边界：' + tex(row['open_boundary']) + '。', r'\par 完整原稿：' + path(row['path']) + '；SHA-256：' + path(row['sha256']) + '。', r'\par 原稿证明导航：']
    for section in row['sections']:
        lines.append(tex(re.sub(r'^#+\s*', '', section['heading'])) + '（原稿 L' + str(section['line']) + '）；')
(OUT / 'chapters/appendix-notes.tex').write_text('\n'.join(lines) + '\n')

lines = [r'\chapter{已验公开声明与真实前提}', r'\label{app:claims}', '以下为原统一基线中实际完成类型及公理锥检查的45个选定声明；类型全文见仓库 ' + path('verification/baseline/FinalPublicAudit.log') + '。标准三公理锥不消除命题的显式条件。当前机器重建应运行 ' + path('Lean/scripts/verify_closeout.py') + '，不以旧回执冒充新运行。']
for number, row in enumerate(claims, 1):
    lines += [r'\section{公开声明 C' + f'{number:02d}' + '}', r'\noindent 标识：' + path(row['id']) + '。\par ' + tex(row['scope']) + '。', r'\par 声明：' + path(row['owning_declaration']) + '。', r'\par 实际公理锥：' + ', '.join(path(x) for x in row['actual_axioms']) + '。']
(OUT / 'chapters/appendix-claims.tex').write_text('\n'.join(lines) + '\n')

lines = [r'\section{主研究域之外的补充来源}', '额外1841条候选已完成归属登记；这不是1841项成果，也不是逐稿数学复验。补审产生以下11个编辑性补充主题，并回接已有28机制。迁移只保留有接班价值的全文与必要证据，不携带全部旧对象库；完整所选来源和未审边界见仓库 ' + path('research/SOURCES.md') + '。']
for row in extras:
    lines += [r'\subsection{' + row['id'] + '：' + heading(row['title']) + '}', r'\paragraph{目标与可复用内容} ' + tex(row['goal']) + ' ' + tex(row['reusable_positive']), r'\paragraph{未闭或未核边界} ' + tex(row['first_unproved_or_unverified']), r'\paragraph{与原机制关系} ' + tex(row['relation_to_existing_28_routes']), r'\paragraph{证据层级} ' + tex(row['verdict'])]
(OUT / 'extra-source-summary.tex').write_text('\n'.join(lines) + '\n')

source = (ROOT / 'papers/core/P5b.tex').read_text()
keys = ['CaoHsiung2026', 'Babai1986', 'Helfgott2018', 'DallaVoltaSiemons2012']
entries = []
for key in keys:
    match = re.search(r'\\bibitem\{' + key + r'\}(.*?)(?=\\bibitem|\\end\{thebibliography\})', source, re.S)
    assert match
    entries.append(r'\bibitem{' + key + '}' + match[1])
(OUT / 'bibliography.tex').write_text(r'\begin{thebibliography}{9}' + '\n' + '\n'.join(entries) + r'\end{thebibliography}' + '\n')
print(json.dumps({'routes': len(routes), 'notes': len(notes), 'claims': len(claims), 'extra_topics': len(extras), 'source_scope': 'repository-local only'}))
