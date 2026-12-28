"""Checks that the website's pages, and the repository's guides, cite only declarations that exist.

Run from the root of the repository, after the extractor:

    python3 docs/site/check.py

Every `[[Name]]` in `docs/site/pages/*.md`, and every name a `{{decl …}}`, `{{list …}}`,
`{{graph …}}`, `{{trust …}}` or `{{map …}}` line gives, must name exactly one declaration of
`docs/site/data/decls.json`: its full name, or the end of exactly one full name. So must every name
after `after:` or `before:` in a `{{plan …}}` line, unless it is the id of another plan of its page.
The site resolves names the same way. A `[[Path/To/Module.lean]]` must name a module.

In the guides (`GUIDES`), every name in backticks must name a declaration in the same way, or a
module, unless it is one of `NOT_DECLARATIONS` or of the guide's own `GUIDE_NAMES`; file names and
code are not names. Every relative link must lead to a file or a folder, and its `#anchor`, if any, to a heading there.

The check fails, and lists what it found, if anything does not.
"""

import json
import pathlib
import re
import sys

SITE = pathlib.Path(__file__).resolve().parent
ROOT = SITE.parent.parent
NAMED = {"decl", "list", "graph", "trust", "map"}

# The guides whose names and links are checked.
GUIDES = ["README.md", "docs/READING.md", "PilLean/README.md", "Zisk/ISA/README.md",
          "Zisk/Airs/README.md", "Zisk/RiscV/README.md"]

# What the guides put in backticks that is not a declaration of this repository.
NOT_DECLARATIONS = {
    # Lean's
    "propext", "Classical.choice", "Quot.sound", "sorry", "bv_decide",
    # PIL's and ZisK's own names
    "airtemplate", "ecall", "fcall", "enable_input_data", "enable_rom_data",
    # variables
    "a", "b", "c", "n", "t", "M", "N", "prog",
}

# The same, for one guide only.
GUIDE_NAMES = {
    "Zisk/ISA/README.md": {
        # registers and operations
        "r1", "r39", "HALT", "PUBOUT", "COPYB", "FCALL_PARAM", "FCALL", "FCALL_GET",
        # Lean's
        "simp",
    },
    "Zisk/Airs/README.md": {
        # PIL's names, and an operation
        "padding_size", "continuous_addresses", "stack_enabled", "SH3ADD",
    },
    "Zisk/RiscV/README.md": {
        # registers and CSRs
        "ra", "x1", "a0", "a1", "r0", "r32", "r39", "rd",
        "mepc", "mtvec", "mstatus", "mcause", "mtval", "marchid", "cycle", "instret", "time",
        # instructions
        "lr", "sc", "mret", "csrrw", "jalr", "HALT",
        # names in ZisK's Rust code, in ELF and in sail-riscv
        "halt_with_error", "sc_w", "CSR_PRECOMPILED", "exec", "ro", "PF_X",
        "sail_model_init", "pma_regions", "cancel_reservation",
        # a program, and an extension that does not exist yet
        "P", "Xzisk",
    },
}

# A name in backticks: an identifier, possibly qualified, and not a file name.
NAME = re.compile(r"[A-Za-z_][\w.']*")
FILE = re.compile(r"\.(lean|pil|rs|md|toml|json|py|sh|typ)$")


def resolve(name, names):
    """The declaration `name` stands for, or why there is none."""
    if name in names:
        return name, None
    found = [n for n in names if n.endswith("." + name)]
    if len(found) == 1:
        return found[0], None
    if not found:
        return None, "not found"
    return None, "ambiguous: " + ", ".join(sorted(found)[:5])


def slug(heading):
    """The anchor GitHub gives a heading."""
    text = re.sub(r"[^\w\- ]", "", heading.strip().lower())
    return text.replace(" ", "-")


def check_guides(names, modules):
    """The problems in the guides' names and links, and how many names were checked."""
    errors = []
    checked = 0
    for guide in GUIDES:
        path = ROOT / guide
        text = re.sub(r"^```.*?^```", "", path.read_text(), flags=re.S | re.M)
        others = NOT_DECLARATIONS | GUIDE_NAMES.get(guide, set())
        for ref in re.findall(r"`([^`\n]+)`", text):
            if not NAME.fullmatch(ref) or FILE.search(ref) or ref in others:
                continue
            checked += 1
            if ref in modules:
                continue
            _, why = resolve(ref, names)
            if why:
                errors.append(f"{guide}: `{ref}` {why}")
        for target in re.findall(r"\]\(([^)\s]+)\)", text):
            if re.match(r"[a-z]+:", target):
                continue
            file, _, anchor = target.partition("#")
            dest = (path.parent / file) if file else path
            if not dest.exists():
                errors.append(f"{guide}: link ({target}) leads to no file")
                continue
            if anchor and dest.suffix == ".md":
                headings = re.findall(r"^#+ (.+)$", dest.read_text(), re.M)
                if anchor not in {slug(h) for h in headings}:
                    errors.append(f"{guide}: link ({target}) leads to no heading")
    return errors, checked


def main():
    data = json.loads((SITE / "data" / "decls.json").read_text())
    names = {d["name"] for d in data["decls"]}
    modules = {m["name"] for m in data["modules"]}
    errors = []
    cited = 0
    for page in sorted((SITE / "pages").glob("*.md")):
        text = page.read_text()
        refs = [m.group(1).strip() for m in re.finditer(r"\[\[([^\]|]+)(?:\|[^\]]+)?\]\]", text)]
        plans = []
        for m in re.finditer(r"^\{\{(\w+)([^}]*)\}\}\s*$", text, re.M):
            if m.group(1) in NAMED:
                args = m.group(2).split()
                refs += args[:1] if m.group(1) == "decl" else args
            if m.group(1) == "plan":
                plans.append([part.strip() for part in m.group(2).split("|")])
        ids = {plan[0] for plan in plans}
        for plan in plans:
            for part in plan[2:]:
                key, _, listed = part.partition(":")
                if key.strip() in ("after", "before"):
                    refs += [n for n in listed.split() if n not in ids]
        for ref in refs:
            cited += 1
            if ref.endswith(".lean"):
                module = ref[: -len(".lean")].replace("/", ".")
                why = None if module in modules else "is not a module"
            else:
                _, why = resolve(ref, names)
            if why:
                errors.append(f"{page.name}: [[{ref}]] {why}")
    guide_errors, checked = check_guides(names, modules)
    if errors or guide_errors:
        print("\n".join(errors + guide_errors))
        print(f"{len(errors)} of {cited} citations do not name a declaration; "
              f"{len(guide_errors)} problems in the guides.")
        if guide_errors:
            print("A name in backticks that is not meant to be a declaration goes in "
                  "NOT_DECLARATIONS, or GUIDE_NAMES.")
        return 1
    print(f"All {cited} citations name a declaration, and the guides' {checked} names and their "
          "links are sound.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
