# Rebuild the Chinese article

The eight numbered Markdown files are the editable sources. The typesetter reads the numerical tables from [audit_wings.py](../reproduction/audit_wings.py), checks each Lean file against the archived build and embeds the files and the [source map](references.json) in a self-contained HTML article.

Use Node.js 20 or later and Python 3.10 or later. In this directory run

```sh
npm ci --ignore-scripts
node build.cjs
python readable.py
```

The outputs are `paper.html`, `paper.md` and `review-copy.md`. The last of these corresponds to [paper.zh.md](../paper.zh.md) at the repository root. It includes the three supplementary programs as text. The [published article](../docs/paper.html) and [PDF](../docs/paper.pdf) live separately in `docs/`.

For PDF rendering and browser checks, use a Python environment with Playwright and Chromium installed. The tools can also use a local Chrome installation on Windows. Run

```sh
python print.py --test
python verify_html.py
```

`print.py` writes `paper.pdf` in this directory. Browser and font versions can affect line breaks. `verify_html.py` checks the 161 links to Lean, embedded source digests, offline controls and all 2,197 choices of the three parameters in the graph. Its arithmetic test checks the polynomial identity by cross multiplication.

For a proof-only rebuild see [BUILD.md](../BUILD.md). The typesetter and the browser checks play no role in the formal proof.

## 中文说明

`01-algebra.md` 至 `08-close.md` 是排版源。每页前三行依次为标题、副题和目录短名，三横线分隔页面。单独以 `@` 开头的段落插入图、表或文献。修改数值表时还需核对对应复算程序和 Lean 引理，排版程序不会替代数学检查。

在此目录按上面两组命令执行。第一组生成网页、正文和单文件审读版，第二组需要 Playwright 和 Chromium，生成 PDF 并测试交互。重新排版的文件留在此目录，不会覆盖仓库中的发布版。
