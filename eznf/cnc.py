from eznf import modeler
import time
import utils
from concurrent.futures import ThreadPoolExecutor
from multiprocessing import cpu_count
from dataclasses import dataclass
import os

"""
Because all of the previous code for solving, serializing etc. are done through the modeler
we need duplicate functions here. This is because we are going to be serializing tons of 
slightly different CNF files and it is wasteful to clone/modify the modeler for each one
"""


@dataclass
class CadicalResult:
    time: float
    learned: int
    props: int
    sat: bool


@dataclass
class CnfHeader:
    var_num: int
    clause_num: int


def _solve(base, cube, timeout=None):
    cnf_loc = _serialize(base + cube)
    output, _ = utils.system_call(["cadical", cnf_loc], timeout)
    return output


def _serialize(clauses):
    pass


def cnf_parse_header(cnf_string: str):
    header = cnf_string.split("\n")[0].split(" ")
    return CnfHeader(int(header[2]), int(header[3]))


def add_cube_to_cnf(cnf_loc: str, cube: list[int], tmp_dir):
    cnf_string = open(cnf_loc, "r").read()
    tag = str(time.time())

    header = cnf_parse_header(cnf_string)
    new_num_clauses = header.clause_num + len(cube)

    out = f"p cnf {header.var_num} {new_num_clauses}\n"
    out += "\n".join(cnf_string.split("\n")[1:])

    for lit in cube:
        out += f"{lit} 0\n"

    f = open(os.path.join(tmp_dir, f"{tag}.cnf"), "w+")
    f.write(out)
    f.close()
    return os.path.join(tmp_dir, f"{tag}.cnf")


def cadical_parse_results(cadical_output: str):
    stats_str = cadical_output.split("[ statistics ]")[-1].split("[ resources ]")[0]

    learned = int(stats_str[stats_str.find("learned") :].split(":")[1].split("per")[0].strip().split(" ")[0])
    props = int(stats_str[stats_str.find("propagations") :].split(":")[1].split("per")[0].strip().split(" ")[0])
    time_str = cadical_output.split("[ resources ]")[-1]
    time_loc = time_str.find("total process time since initialization")
    time_str = time_str[time_loc:]
    time = float(time_str.split(":")[1].split("seconds")[0].strip())
    sat = True
    if "UNSATISFIABLE" in cadical_output:
        sat = False

    return CadicalResult(time, learned, props, sat)


def run_cubes(
    m: modeler.Modeler,
    cubes: list[list[int]],
    log_file=None,
    num_procs=cpu_count() // 2,
    timeout=None,
):
    if m._qbf or m._max_sat or len(m._kconstraints) != 0 or len(m._gconstraints) != 0:
        print("cnc only works on CNF formulas")
        exit(1)
    
    m.serialize("tmp/base.cnf")
    executor = ThreadPoolExecutor(max_workers=num_procs)
    base_clauses = m.get_clauses()
    procs = [executor.submit(_solve, base_clauses, cube, timeout=timeout) for cube in cubes]
