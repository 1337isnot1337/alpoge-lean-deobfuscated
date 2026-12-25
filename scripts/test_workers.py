import os
import time
import unittest
from unittest.mock import patch

import workers


class RunEachTest(unittest.TestCase):
    def test_every_item_runs_and_keeps_its_place(self):
        for count in (1, 4):
            with self.subTest(processes=count), patch.object(workers.os, "cpu_count", return_value=count):
                self.assertEqual(workers.run_each(lambda n: n * n, range(300), chunk=7),
                                 [n * n for n in range(300)])

    def test_first_failure_in_item_order_is_raised(self):
        def check(n):
            if n == 2:
                time.sleep(0.2)
                raise SystemExit("second item")
            if n > 2:
                raise ValueError("later item")

        for count in (1, 4):
            with self.subTest(processes=count), patch.object(workers.os, "cpu_count", return_value=count):
                with self.assertRaisesRegex(SystemExit, "second item"):
                    workers.run_each(check, range(1, 5))

    def test_lost_worker_is_a_failure(self):
        with patch.object(workers.os, "cpu_count", return_value=4), self.assertRaises(RuntimeError):
            workers.run_each(lambda n: os._exit(0), range(4))
