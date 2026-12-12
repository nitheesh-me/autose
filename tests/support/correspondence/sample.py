"""A fixture module for tests/test_correspondence.py: not imported by AutoSE."""

from __future__ import annotations

from dataclasses import dataclass
from typing import ClassVar


@dataclass
class Budget:
    limit: int
    used: int = 0
    KIND: ClassVar[str] = "budget"

    def spend(self, n: int) -> int:
        if n < 0:
            raise ValueError("negative")
        self.used += n
        return self.limit - self.used


class Counter:
    def __init__(self, start: int) -> None:
        self._count = start
        self.history: list[int] = []

    def bump(self) -> int:
        try:
            self._count += 1
        except OverflowError:
            self._count = 0
        self.history.append(self._count)
        return self._count

    @staticmethod
    def zero() -> int:
        return 0


def clamp(x: int, lo: int, hi: int) -> int:
    """Keep *x* within [lo, hi]."""

    def inner(y: int) -> int:
        return y

    if x < lo:
        return lo
    return inner(min(x, hi))
