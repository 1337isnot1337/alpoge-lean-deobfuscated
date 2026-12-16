"""Regression tests for links from the progress table to the review notes."""
import unittest

import update_progress


class HeadingAnchorTest(unittest.TestCase):
    def test_drops_superscripts_in_review_headings(self):
        self.assertEqual(update_progress.heading_anchor("Two inputs for the L² representation"),
                         "two-inputs-for-the-l-representation")
        self.assertEqual(update_progress.heading_anchor("Boolean cells and L² coordinates"),
                         "boolean-cells-and-l-coordinates")

    def test_keeps_non_ascii_letters(self):
        self.assertEqual(update_progress.heading_anchor("Erdős–Szemerédi bounds"), "erdősszemerédi-bounds")

    def test_drops_punctuation_and_keeps_underscores(self):
        self.assertEqual(update_progress.heading_anchor("Why `card_le` holds, twice"),
                         "why-card_le-holds-twice")


if __name__ == "__main__":
    unittest.main()
