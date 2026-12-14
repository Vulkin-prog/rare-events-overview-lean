#!/usr/bin/env python3
"""Verify the cited source PDFs and their page locators with pdftotext -layout."""
from pathlib import Path
import argparse
import csv
import hashlib
import json
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
DOCS = ROOT / "docs"


def check(directory):
    sources = json.loads((DOCS / "locator-sources.json").read_text())
    pages = {}
    for filename, source in sources.items():
        path = directory / filename
        if not path.is_file():
            path = directory / source["doi"].split(".")[-1] / filename
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() != source["sha256"]:
            raise ValueError(f"{filename} has a different digest")
        pages[filename] = subprocess.check_output(
            ["pdftotext", "-layout", str(path), "-"], text=True
        ).split("\f")
    with (DOCS / "source-locators.csv").open(newline="") as stream:
        rows = list(csv.DictReader(stream))
    for row in rows:
        filename = row["file"]
        page = int(row["page"])
        locator = row["source_locator"]
        label = locator.removeprefix("Section ").removeprefix("Appendix ")
        suffix = r"(?![\da-z])" if label != locator else r"(?=\s+\()"
        if row["doi"] != sources[filename]["doi"]:
            raise ValueError(f"Incorrect DOI for {filename}")
        if not re.search(r"^\s*" + re.escape(label) + suffix, pages[filename][page - 1], re.M):
            raise ValueError(f"Missing heading for {locator} on page {page} of {filename}")
    print(f"Verified {len(pages)} files and {len(rows)} headings")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="directory with the six exact source PDFs")
    check(parser.parse_args().directory)
