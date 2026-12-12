"""Check the final published-in-print numbers and the two local verification records."""
import hashlib
import json
from pathlib import Path
import re
import pymupdf

ROOT = Path(__file__).resolve().parent.parent


def require(ok, label):
    if not ok:
        raise ValueError(label)


def inspect(folder, file):
    path = ROOT/folder/(file+".pdf")
    data = path.read_bytes()
    with pymupdf.open(stream=data,filetype="pdf") as doc:
        pages = [" ".join(pg.get_text().replace("−","-").split()) for pg in doc]
        require(len(pages)==1 or all(len(s)>220 for s in pages), "blank page")
        require(all("??" not in s and "\ufffd" not in s for s in pages),"unresolved characters")
        require(all(0<=link["page"]<len(doc) for pg in doc for link in pg.get_links()
                    if link["kind"] == pymupdf.LINK_GOTO), "invalid internal link")
    sha = hashlib.sha256(data).hexdigest()
    if file.startswith("erdos"):
        require(sha in (path.parent/"VERIFICATION.md").read_text(), "stale build report")
        require("working revision" in pages[0].lower(), "version label")
    print(path.name,len(pages),"pages, SHA-256",sha)
    return pages


main=inspect("effective_main","erdos287_effective_main")
density=inspect("double_exp_density1","erdos287_double_exp_density1")
guide=inspect("effective_main","lift_review")
require((len(main),len(density),len(guide))==(49,33,1), "update guide and reading maps for repagination")
require("Identification of the sharp sum" in main[40] and "0.000984" in main[41],
        "guide pointer")
require("Sieve-window prime pair" in density[19] and "0.00096" in density[20],
        "density guide pointer")
jdata=json.loads((ROOT/"effective_main"/"table4_exact.json").read_text())
require(jdata["source_sha256"]==hashlib.sha256((ROOT/"effective_main"/"erdos287_effective_main.tex").read_bytes()).hexdigest(),"old table")
for row in jdata["rows"]:
    b=row["B"]
    visible=f"{row['j']} {row['r']} {row['Q']} {b[0]}.{b[1:7]} × 10{len(b)-1}"
    require(" "+visible+" " in main[46],"Table 4 "+visible)
require(len(jdata["rows"])==37,"Table 4 count")
src=(ROOT/"double_exp_density1"/"erdos287_double_exp_density1.tex").read_text()
data=re.findall(r"\\CoeffRow\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(\d+)\}\{(-?\d+)\}",src)
require(len(data)==218, "appendix size")
for i,(index,a,b,c,d,x) in enumerate(data,1):
    page=density[30 if i<=110 else 31]
    require(int(index)==i and page.count("No.")==2 and
            f" {i} ({a}; {b}, {c}, {d}) {x} " in page+" ", "Appendix row "+index)
print("PASS. Printed Table 4 (37 rows), Appendix B (218 rows), guide, internal targets and report hashes.")
