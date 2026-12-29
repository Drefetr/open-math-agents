"""Check the stand-alone part of 95-108. Use separate drivers for 107,109,110."""
import importlib.util
import os
from graphlib import TopologicalSorter
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
from tempfile import TemporaryDirectory

par = Path(sys.argv[1]).resolve()
spec = importlib.util.spec_from_file_location("driver", par/"94-synthesis/lean.py")
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
os.environ.update(LC_ALL="C", LEAN_NUM_THREADS="2")
os.environ.pop("LEAN_PATH", None)
driver.bin_dir = Path(sp.check_output(["lean", "--print-prefix"], text=True).strip())/"bin"
ver = sp.check_output([driver.bin_dir/"lean", "--version"], text=True).strip()
driver.require("version 4.33.1," in ver and "819816b2e0a3bf405af45ae5c7af2491d8f5bee6" in ver, ver)
print(ver)
with TemporaryDirectory() as root:
    build = driver.build = Path(root)
    os.environ["LEAN_PATH"] = str(build)
    graph = {}
    for i in (*range(95,107),108):
        for f in sorted(par.glob(f"{i}-*/*.lean")):
            driver.require(not (build/f.name).exists(),f.name)
            shutil.copyfile(f,build/f.name)
            graph[f.stem] = [m for m in re.findall(r"^import (\S+)", f.read_text(), re.M)
                             if m.split(".")[0] not in ("Init","Std")]
    driver.require(len(graph)==20,"inventory")
    here = Path(__file__).resolve().parent
    shutil.copyfile(here/"Bridge111.lean",build/"Bridge111.lean")
    graph["Bridge111"] = []
    count = 0
    for name in TopologicalSorter(graph).static_order():
        reports = driver.check_module(name)
        count += len(reports)
        print(name,len(reports),flush=True)
    (build/"All111.lean").write_text("".join("import "+name+"\n" for name in graph))
    driver.check_module("All111")
    sp.run([driver.bin_dir/"leanchecker","-v","--fresh","All111"],cwd=build,check=True)
    print("PASS",len(graph),"modules,",count,"reports, individual and fresh replay")
