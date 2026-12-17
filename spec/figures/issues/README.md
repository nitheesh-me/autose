# Issue figures

Typst sources for the diagram attached to each model-finding issue. `_style.typ` holds the shared
layout: the input, what the Decision Record says, and what the code does, with the failing step
in red. The rendered PNGs are attached to the issues themselves, not kept here.

```sh
cd spec/figures/issues
typst compile --root . <name>.typ <name>.png --ppi 200
```
