# Issue figures

Typst sources for the diagram attached to each model-finding issue. `_style.typ` holds the shared
layout: the input, what the Decision Record says, and what the code does, with the failing step
in red. The rendered PNGs are uploaded to the issues themselves, not kept here; each issue body
also carries the same diagram as a Mermaid block.

```sh
cd spec/figures/issues
typst compile --root . <name>.typ <name>.png --ppi 200
```
