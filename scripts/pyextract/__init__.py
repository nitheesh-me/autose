"""Mechanical Python -> Lean extraction for AutoSE, after Charon/Aeneas.

* ``frontend``: mypy builds the typed tree of ``src/`` (the rustc/MIR role Charon plays).
* ``lean``: each function in the supported subset becomes a Lean ``def`` in ``Py.M``, Python's
  exceptions over a partial-fixpoint monad (Aeneas's ``Result``). Imperative bodies map onto
  Lean's ``do`` notation: ``let mut``, ``for``, ``break``, ``return``, ``try``/``catch``.
* ``harness``: the generated Lean dispatcher behind ``py-extracted``, and the manifest the
  differential tests read (``tests/model/test_extracted.py``).

What is out of the subset is reported, ranked by how many functions it blocks, so the next piece
of work is always the construct that unblocks the most code. See ``spec/EXTRACTION.md``.
"""
