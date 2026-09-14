# 可重建中文研究报告

主源 `report.tex`，生成产物 `report.pdf`（不入Git，宜附于Release）。这是从原收尾报告整理出的仓库自足版本，不依赖旧审计树、旧sourcebooks目录或绝对路径。

## 构建

需要 Python 3、XeLaTeX、ctex/常用LaTeX扩展、Poppler 的 `pdfinfo`/`pdftotext`，以及 Noto CJK 与 DejaVu 字体。Ubuntu 可安装 `texlive-xetex texlive-lang-chinese texlive-latex-extra fonts-noto-cjk fonts-dejavu poppler-utils`。

```sh
cd papers/report
python3 build_report.py
```

脚本先由本目录 `data/` 的小型索引生成路线、原稿、声明和补充主题导航；核对仓库 `research/notes/` 的23份原稿哈希，读取 `papers/core/` 的完整论文。它不会从旧服务器复制任何材料。

随后实际编译 P1、P5b 与总报告，检查缺字、缺引用、越界盒，提取文本并核28条机制、23份小稿、11个补充主题及真实信任边界。45个声明的原验收类型/公理全文在 [基线审计](../../verification/baseline/FinalPublicAudit.log)。文本校验不是新的数学证明。

持久编辑点：正文 `chapters/01-*` 至 `07-*`、`verification-status.tex`、`data/` 与生成器。不要修改生成的 `06-routes-generated.tex`、`appendix-notes.tex`、`appendix-claims.tex`、`extra-source-summary.tex`、`bibliography.tex` 后再运行生成器。

输出日志与 `BUILD_VERIFICATION.json` 留在 `build/`；不把这些可重建中间件和重复PDF提交。历史原件中的旧状态是历史记录，当前 Lean 与开放问题状态分列在仓库研究文档中。独立新clone的结果必须以对应commit的实际运行记录为准。
