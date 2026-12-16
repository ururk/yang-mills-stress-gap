#!/bin/sh
set -eu
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
export ELAN_TOOLCHAIN="$(cat "$here/../lean-toolchain")"
mathlib_path=$(cd "$here/.." && lake env printenv LEAN_PATH)
out=$(mktemp -d "${TMPDIR:-/tmp}/yang-mills.XXXXXX")
printf 'Clean build in %s\n' "$out"
cd "$here"
shasum -a 256 -c sources.sha256
mkdir "$out/OMAStatements" "$out/OMAReductions"
cp OMAStatements/*.lean "$out/OMAStatements/"
cp OMAReductions/*.lean "$out/OMAReductions/"
cp -R YangMills "$out/"
cp build_interface.py build_analysis.py "$out/"
cp -L ./*.lean "$out/"
cd "$out"
export LEAN_PATH="$out:$mathlib_path"
lean --version
build_module() {
  printf 'Compiling %s\n' "$1"
  lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$1.olean" "$1.lean"
}
name=wpc_yang_mills_existence_and_mass_gap
python3 -I build_interface.py lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false &
interface=$!
build_module "OMAStatements/S_$name"
build_module WardIntegrable &
ward=$!
(
  build_module "OMAReductions/R_${name}_R1"
  build_module "OMAReductions/R_${name}_R1_H2_R1"
  build_module Lower
) &
p1=$!
(
  build_module "OMAReductions/R_${name}_R2"
  build_module FalseTransfer
  build_module Probe
) &
p2=$!
(
  build_module FinitePacket
  build_module Quadratic
) &
p3=$!
build_module Spectral
(
  build_module Excitation
  build_module PhaseDecay
) &
phase=$!
build_module Detection
wait "$interface"
wait "$ward"
wait "$phase"
(
  build_module NovemberTheory
  build_module NovemberTrace
) &
transfer=$!
build_module WilsonPair &
lattice=$!
wait "$p2"
build_module WordProbe
wait "$p3"
build_module FiniteCriterion
wait "$p1"
build_module Converse
wait "$transfer"
wait "$lattice"
(
  build_module WilsonPhase
  build_module Reflection
  build_module StressDecay
  build_module Moments
) &
decay=$!
build_module November
wait "$decay"
build_module StressCriterion
python3 -I build_analysis.py lean -j 2 -DautoImplicit=false -DrelaxedAutoImplicit=false
lean -DautoImplicit=false -DrelaxedAutoImplicit=false Audit.lean > audit.log
cat audit.log
python3 -I - <<'PY'
import pathlib,re
s=pathlib.Path("audit.log").read_text()
decls=re.findall(r"^#print axioms (\S+)",pathlib.Path("Audit.lean").read_text(),re.M)
s=s.replace("does not depend on any axioms","depends on axioms: []")
entries=re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",s)
assert len(set(decls))==len(decls)==1441 and [x[0] for x in entries]==decls
for name,axioms in entries:
    expected={'propext','Classical.choice','Quot.sound'}
    if name in {'WilsonCut.mirror_involutive', 'WilsonStrip.center_next',
                'WilsonStrip.mirror_slice', 'WilsonStrip.shift_end', 'Pressure.grow',
                'Rect.time_involutive', 'Rect.time_shift', 'Rect.mirror_involutive',
                'Rect.boundary', 'Rect.center_next', 'Rect.shift_end', 'Rect.on_cube',
                'Orbit.tip_time', 'Orbit.shifted_tip', 'Cluster.clip_eq', 'Bond.far_time', 'Bond.corners',
                'Chess.twice', 'Chess.offset_ne', 'Frost.along_succ',
                'Count.box_time', 'Count.box_space'}:
        expected.remove('Classical.choice')
    if name in {'Pressure.along_double', 'Pressure.frame_along', 'Pressure.frame_grow',
                'Pressure.frame_start', 'Flow.size_next', 'Seam.step_current', 'Orbit.conjugate', 'Cluster.clip_le', 'Cluster.clip_mono',
                'Chess.axis_pos'}:
        expected={'propext'}
    if name in {'Seam.step_ge', 'Seam.step_le', 'Cluster.clip_min', 'Frost.distinct'}:
        expected=set()
    assert set(axioms.replace(' ','').replace('\n','').split(',')) - {''} == expected,name
print("All 1441 axiom audits passed.")
PY
