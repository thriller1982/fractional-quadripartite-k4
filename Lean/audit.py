"""Check the axiom reports printed by Audit.lean in the CI job."""
from pathlib import Path
import re
import sys

expected = set("""capacityCut threeCosts sixCosts squareLower linkRemainder linkCombine largeLinkCut smallLinkCut transport attainable repair realize decompose_of_load decompose_of_repair capSlack columnDeficit averageDeficit rowFloor insertionCut transportWeighted rectangleRows insertBound regularInsertion weightedInsertion incidentTransport glue assemble allowance_total decomposition_of_six coupling_symmetry projectLink shrinkLink shareBounds margins_of_vertices six_of_vertex_masses triLoad triLines joinTriangle Regular.joint extension regularExtension weightedExtension triangleMeasure limitSlack rowScalar columnScalar capPoint capRow capColumn capRectangle capAverage capRegular Across.special bridgePair oppositeMass contractFour sixProjections oneInsertion jointSystem edgeDegree denseSystem tupleDecomposition nineTenths fractionalK4 paperStatement""".split())
allowed = {"propext", "Classical.choice", "Quot.sound"}
log = Path(sys.argv[1]).read_text(encoding="utf-8")
seen = set()
for name, deps in re.findall(r"'Quadripartite\.([\w.]+)' depends on axioms: \[([^\]]*)\]", log):
    unexpected = {s.strip() for s in deps.split(",")} - allowed
    if unexpected:
        sys.exit(f"Unexpected dependencies for {name}: {unexpected}")
    seen.add(name)
if expected != seen:
    sys.exit(f"Audit mismatch: {expected ^ seen}")
print(f"Checked {len(seen)} lemma reports.")
