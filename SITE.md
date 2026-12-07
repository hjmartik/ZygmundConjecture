# Previewing and rebuilding the website

These instructions explain how to preview and rebuild the optional website
from the repository's Markdown and Lean files. The generated pages in `docs/`
present the mathematical statements, specification guide, verification
instructions and browsable Lean sources.

For a local preview from the repository root:

```sh
python3 -m http.server 8000 --bind 127.0.0.1 --directory docs
```

Then open `http://127.0.0.1:8000`. The site serves its own copy of MathJax
3.2.2 to typeset formulas in the guides and declaration reference.

The HTML is generated from the Markdown documents and exact Lean source
inventory. Displayed equations use GitHub's fenced `math` blocks; inline math
uses dollar-and-backtick delimiters. Equation references use the same numbers
in both editions. The website places those numbers at the right margin.

To rebuild the pages locally (optional), use Node.js 20+ and Marked 17.0.5:

```sh
npm install --prefix .tools/site --ignore-scripts --save-exact marked@17.0.5
node tools/build-site.mjs --marked-module .tools/site/node_modules/marked/lib/marked.esm.js
```

Marked is used only when building the website.

The [published website](https://hjmartik.github.io/ZygmundConjecture/) serves
the generated pages in `docs/`. The same guides can also be read as rendered
Markdown in the [GitHub repository](https://github.com/hjmartik/ZygmundConjecture).

## Lean library browser

The specification reference organizes the independent Lean statements by declaration. Its search also finds named proofs throughout the library. From a statement, choose **source** to read its declaration or follow a proof link. Results with two proof routes identify each by its mathematical method.

In a theorem guide, expand **Lean statement** and select a project definition to read its body beneath the statement. **Reading the Lean definitions** offers the same view for the terms used in the guides. **Open in source** and **Specification reference** open the file and the declaration entry.

In the source browser, **Go to name or file…** finds declarations, including private helpers, and modules by name or path. Press **/** or **⌘K** (**Ctrl+K** on Windows or Linux) to open it. **Find references** in a name card lists the lines where Lean recorded an explicit use of that declaration. Implicit uses by tactics or instance search are omitted.

In a proof, follow a project lemma to its definition in the source browser. Hover over a name to see its type and documentation, or select **Inspect names** to use the keyboard or touch. A diamond beside a line opens the hypotheses and goals recorded by Lean. If several tactics begin on the same line, the panel lets you choose the step.

In the source browser and declaration reference, linked Lean and Mathlib names open their source at the revision used here. The hover card also offers the current Mathlib documentation. The **Theme** menu applies across the guides, source and declaration reference.

The API pages in `docs/api/` are generated with doc-gen4 on Lean 4.36.0. An ordinary website rebuild reuses them. To regenerate them, build the independent specification with Lake and use a separate doc-gen4 checkout. From the root of the public repository, using a fresh temporary directory:

```sh
work=$(mktemp -d)
git clone https://github.com/leanprover/doc-gen4.git "$work/doc-gen4"
git -C "$work/doc-gen4" checkout --detach b3ed25bf7905565f793c47f2a13737d742d96f14
git -C "$work/doc-gen4" apply "$PWD/tools/site/doc-gen4-equations.patch" "$PWD/tools/site/doc-gen4-upstream.patch"
(cd "$work/doc-gen4" && lake build)
revision=$(git rev-parse HEAD)
(cd lean && lake build +Zygmund.Statements:elabArts +Zygmund.Specification:elabArts && \
  lake env node ../tools/site/build-api.mjs "$work/doc-gen4/.lake/build/bin/doc-gen4" "$work/output" "$revision")
```

The two patches retain long definition equations and the elaborated names needed to link upstream declarations. Replace the staged website’s `docs/api/` with the contents of `$work/output/doc/`, then run the website generator above. Project source links use the original line numbers in the website’s source browser.


### Highlighted proof sources

The website generator colors the original source using Verso and links uses of library declarations to the locations recorded by Lean 4.36.0. The compact source index in `tools/site/source-index.json.gz` lets an ordinary website build reuse that information. Each entry is bound to its source file by SHA-256. The reader’s browser fetches type information and tactic states for the part of a file being inspected.

To regenerate the index after changing Lean sources, use the matching Verso release and a fresh work directory. From the repository root:

```sh
work=$(mktemp -d)
git clone --branch v4.36.0 https://github.com/leanprover/verso.git "$work/verso"
git -C "$work/verso" checkout --detach 6674cf83c82a2c260bf5827d44e58f26568f7cbe
git -C "$work/verso" apply "$PWD/tools/site/notation-verso.patch"
(cd "$work/verso" && lake build verso-literate)
revision=$(git rev-parse HEAD)
(cd lean && lake build Zygmund ZygmundExamples && \
  lake env node ../tools/site/collect-source.mjs \
    "$work/verso/.lake/build/bin/verso-literate" "$work/source" "$revision")
```

The Verso patch records where Lean expands finite-sum notation and retains the elaborated names in printed types and signatures. The collector also indexes upstream declaration locations and the project’s named proofs. Regenerate the declaration pages if their upstream links have changed, then run the website generator. The finished site serves static files.

## Website software

The site includes MathJax 3.2.2, its [Apache license](tools/site/vendor/mathjax-3.2.2/LICENSE),
and the [notices for the renderer, accessibility tools, and fonts](tools/site/vendor/mathjax-3.2.2/THIRD-PARTY-NOTICES.txt). The declaration reference
uses doc-gen4, and the source browser uses highlighting data produced with Verso.
See the [tooling notices](tools/site/licenses/tooling-notices.txt) and the
[Verso license](tools/site/licenses/verso.txt).
