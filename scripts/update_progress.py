"""Refresh the teaching progress bar, counts and review links from the verification ledger."""
from pathlib import Path
import re

import verification

BAR = Path(".github/teaching-progress.svg")


def bar(checked, total, description="whole-file teaching translations checked"):
    return f"""<svg xmlns="http://www.w3.org/2000/svg" width="540" height="18" viewBox="0 0 540 18" role="img" aria-labelledby="label">
  <title id="label">{checked} of {total} {description} ({checked / total:.1%})</title>
  <rect width="540" height="16" y="1" rx="4" fill="#94a3b8" opacity=".3"/>
  <rect width="{540 * checked / total:.3f}" height="16" y="1" rx="3" fill="#168580"/>
</svg>
"""


def main():
    notes = Path("VERIFICATION.md").read_text()
    sections = {}
    for title, body in re.findall(r"^## (.+?)\n(.*?)(?=^## |\Z)", notes, re.M | re.S):
        for module in re.findall(r"^\| ([PQR]\.M\d+) \|", body, re.M):
            sections[module] = re.sub(r"[^a-z0-9 ]", "", title.lower()).replace(" ", "-")
    checked = {row["module"] for row in verification.rows(verification.RECORDS)}
    if checked != sections.keys():
        raise SystemExit("Review notes and data/checked.tsv disagree")

    def mark(match):
        module, links = match.groups()
        links = links.split(" · [Checked](VERIFICATION.md")[0]
        if module in checked:
            links += f" · [Checked](VERIFICATION.md#{sections[module]})"
        return f"| {module} | {links} |"

    path = Path("PROGRESS.md")
    progress, count = re.subn(r"^\| ([PQR]\.M\d+) \| (.+) \|$", mark, path.read_text(), flags=re.M)
    progress = re.sub(r"\*\*[\d,]+\*\* project 11 files", f"**{count:,}** project 11 files", progress)
    total = count + len(list(Path("EntryPoints").glob("*/*.lean")))
    for file, text in [(path, progress), (Path("README.md"), Path("README.md").read_text())]:
        for label, value in [("whole-file translations", total), ("checked translations", len(checked)),
                             ("drafts remaining", total - len(checked))]:
            text = re.sub(r"[\d,]+ " + label, f"{value:,} {label}", text)
        file.write_text(text)
    BAR.write_text(bar(len(checked), total))


if __name__ == "__main__":
    main()
