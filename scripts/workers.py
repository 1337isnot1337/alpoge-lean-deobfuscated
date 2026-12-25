"""Run independent checks at the same time. Every item is still checked."""
from concurrent.futures import ProcessPoolExecutor
import multiprocessing
import os

LIMIT = 4
_loop = None


def _call(number):
    function, items = _loop
    return function(items[number])


def run_each(function, items, chunk=1):
    """Return list(map(function, items)), using up to LIMIT processes. As in a plain loop,
    the first failure in item order is raised. Forked workers share the data already loaded."""
    global _loop
    items = list(items)
    count = min(LIMIT, os.cpu_count() or 1)
    if count == 1 or "fork" not in multiprocessing.get_all_start_methods():
        return list(map(function, items))
    _loop = function, items
    try:
        with ProcessPoolExecutor(count, multiprocessing.get_context("fork")) as pool:
            return list(pool.map(_call, range(len(items)), chunksize=chunk))
    finally:
        _loop = None
