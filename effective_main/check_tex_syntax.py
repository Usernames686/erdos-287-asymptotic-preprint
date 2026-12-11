#!/usr/bin/env python3
"""Dependency-free static checks for a LaTeX manuscript."""

from pathlib import Path
import re
import sys


TEX_PATH = Path(__file__).with_name("erdos287_effective_main.tex")
CJK = re.compile(r"[\u3400-\u4dbf\u4e00-\u9fff\uf900-\ufaff]")
ENVIRONMENT = re.compile(r"\\(begin|end)\s*\{([^{}]+)\}")
LABEL = re.compile(r"\\label\s*\{([^{}]+)\}")
REFERENCE = re.compile(r"\\(?:ref|eqref)\s*\{([^{}]+)\}")
CITATION = re.compile(r"\\cite(?:\[[^\]]*\])?\s*\{([^{}]+)\}")
BIBITEM = re.compile(r"\\bibitem(?:\[[^\]]*\])?\s*\{([^{}]+)\}")


def uncomment(text):
    lines = []
    for line in text.splitlines():
        for index, char in enumerate(line):
            if char != "%":
                continue
            backslashes = 0
            cursor = index - 1
            while cursor >= 0 and line[cursor] == "\\":
                backslashes += 1
                cursor -= 1
            if backslashes % 2 == 0:
                line = line[:index]
                break
        lines.append(line)
    return "\n".join(lines)


def check_braces(text, errors):
    stack = []
    index = 0
    while index < len(text):
        char = text[index]
        if char == "\\":
            index += 2
            continue
        if char == "{":
            stack.append(index)
        elif char == "}":
            if not stack:
                errors.append(f"unmatched closing brace at character {index}")
            else:
                stack.pop()
        index += 1
    if stack:
        errors.append(f"{len(stack)} unmatched opening brace(s)")


def check_environments(text, errors):
    stack = []
    for match in ENVIRONMENT.finditer(text):
        action, name = match.groups()
        if action == "begin":
            stack.append((name, match.start()))
        elif not stack:
            errors.append(f"end of {name} without a matching begin")
        else:
            opened, _ = stack.pop()
            if opened != name:
                errors.append(f"environment mismatch: began {opened}, ended {name}")
    if stack:
        errors.extend(f"environment {name} has no matching end" for name, _ in stack)


def check_math_delimiters(text, errors):
    dollar_open = False
    bracket_stack = []
    index = 0
    while index < len(text):
        char = text[index]
        if char == "\\":
            if index + 1 < len(text) and text[index + 1] == "\\":
                index += 2
                continue
            if index + 1 < len(text) and text[index + 1] in "[]":
                delimiter = text[index + 1]
                if delimiter == "[":
                    bracket_stack.append(index)
                elif not bracket_stack:
                    errors.append(f"unmatched \\] at character {index}")
                else:
                    bracket_stack.pop()
                index += 2
                continue
            index += 2
            continue
        if char == "$":
            dollar_open = not dollar_open
        index += 1
    if dollar_open:
        errors.append("unmatched $ math delimiter")
    if bracket_stack:
        errors.append(f"{len(bracket_stack)} unmatched \\[ math delimiter(s)")


def duplicates(items):
    seen = set()
    repeated = set()
    for item in items:
        if item in seen:
            repeated.add(item)
        seen.add(item)
    return sorted(repeated)


def main():
    if len(sys.argv) > 2:
        print(f"Usage: {Path(sys.argv[0]).name} [TEX_FILE]", file=sys.stderr)
        return 2
    tex_path = Path(sys.argv[1]) if len(sys.argv) == 2 else TEX_PATH
    errors = []
    try:
        raw = tex_path.read_text(encoding="utf-8")
    except OSError as error:
        print(f"ERROR: cannot read {tex_path}: {error}", file=sys.stderr)
        return 1

    text = uncomment(raw)
    if CJK.search(text):
        errors.append("CJK characters remain in the TeX source")

    check_braces(text, errors)
    check_environments(text, errors)
    check_math_delimiters(text, errors)

    labels = LABEL.findall(text)
    repeated_labels = duplicates(labels)
    if repeated_labels:
        errors.append("duplicate labels: " + ", ".join(repeated_labels))

    defined_labels = set(labels)
    missing_refs = sorted(set(REFERENCE.findall(text)) - defined_labels)
    if missing_refs:
        errors.append("undefined references: " + ", ".join(missing_refs))

    bibitems = BIBITEM.findall(text)
    repeated_bibitems = duplicates(bibitems)
    if repeated_bibitems:
        errors.append("duplicate bibliography keys: " + ", ".join(repeated_bibitems))
    defined_bibitems = set(bibitems)
    cited = {
        key.strip()
        for group in CITATION.findall(text)
        for key in group.split(",")
    }
    missing_cites = sorted(cited - defined_bibitems)
    if missing_cites:
        errors.append("undefined citations: " + ", ".join(missing_cites))

    if errors:
        for error in errors:
            print(f"FAIL: {error}", file=sys.stderr)
        return 1

    print(
        "PASS: braces, environments, math delimiters, references, citations, "
        "and CJK scan"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
