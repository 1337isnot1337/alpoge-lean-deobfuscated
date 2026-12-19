"""Check local Lean references when only the text of existing guides changed.

Run in a disposable checkout. routes.status depends on guide existence, so
additions, removals and renames still need the complete source checks.
"""
import os
from pathlib import Path
import re
import subprocess


def changed_guides(base, head):
    if base == "0" * 40 or not all(re.fullmatch(r"[0-9a-f]{40}", sha) for sha in (base, head)):
        return []
    try:
        if subprocess.check_output(["git", "rev-parse", "HEAD"]).decode().strip() != head:
            return []
        diff = subprocess.check_output([
            "git", "diff-tree", "--no-commit-id", "-r", "--raw", "-z",
            "--ignore-submodules=none", "--no-renames", base, head, "--",
        ])
    except subprocess.CalledProcessError:
        return []
    if not diff or not diff.endswith(b"\0"):
        return []
    fields = diff[:-1].split(b"\0")
    guides = []
    for change, path in zip(fields[::2], fields[1::2], strict=True):
        if not (change.startswith(b":100644 100644 ") and change.endswith(b" M")
                and re.fullmatch(rb"Guides/(?:[\w-]+/)*[\w-]+\.md", path)):
            return []
        guides.append(Path(path.decode()))
    return guides


def references(guides):
    for guide in guides:
        text = guide.read_text(encoding="utf-8")
        for link, fragment in re.findall(r"\]\(([^)\s#]+\.lean)(#[^)\s]*)?\)", text):
            if "://" in link:
                continue
            path = Path(os.path.normpath(guide.parent / link))
            if not re.fullmatch(r"(?:[\w-]+/)*[\w-]+\.lean", path.as_posix()):
                raise ValueError(f"{guide}: unsupported source path {link}")
            match = re.fullmatch(r"#L([1-9]\d*)(?:-L([1-9]\d*))?", fragment)
            if fragment and not match:
                raise ValueError(f"{guide}: malformed line reference {link}{fragment}")
            first = int(match[1]) if match else 1
            last = int(match[2]) if match and match[2] else first
            yield guide, path, first, last


def check_links(guides):
    refs = list(references(guides))
    paths = sorted({path for _, path, _, _ in refs})
    if any(not p.exists() for p in paths):
        # Request all target blobs in one Git operation, even for a long guide.
        subprocess.run(["git", "-c", "core.sparseCheckoutCone=false", "sparse-checkout", "add", "--stdin"],
                       input="".join(f"/{p.as_posix()}\n" for p in paths),
                       text=True, check=True)
    lengths = {}
    for path in paths:
        if path.resolve() != path.absolute() or not path.is_file():
            raise ValueError(f"Expected a regular source file: {path}")
        lengths[path] = len(path.read_bytes().splitlines())
    for guide, path, first, last in refs:
        if not first <= last <= lengths[path]:
            raise ValueError(f"{guide}: invalid reference to {path} lines {first}–{last}")
    print(f"Checked {len(refs)} local Lean links in {len(guides)} edited guides. "
          "Unchanged source and build records were not reverified.")


if __name__ == "__main__":
    guides = changed_guides(os.environ.get("BASE", ""), os.environ.get("GITHUB_SHA", ""))
    if guides:
        check_links(guides)
        with open(os.environ["GITHUB_OUTPUT"], "a") as out:
            print("guides_only=true", file=out)
