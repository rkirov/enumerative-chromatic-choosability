#!/usr/bin/env python3
"""Write comparator/config.<shard>.json for one CI job: a shard of config.json, or thresholds.json.

The comparator exports and kernel-replays the closure of `theorem_names` only, and consults
`definition_names` only for constants that closure reaches, so running it once per shard checks
exactly what one run over config.json checks. Shards run as parallel CI jobs; the heavy ones
isolate the kernel-decided certificates, whose replay dominates the running time:

* grid3-three: the k = 3 height-three grid theorem (22,157 records in Grid3/Three/Cert/Data/);
* k2n: the K_{2,n} results at list sizes 3, 4, 5 (the AM-GM certificates in TwoDegenerate/K2n/);
* grid4: the height-four grid theorem (the k = 6 exact certificates in GridGen/Four/Small6/,
  79,439 column types, about 20 minutes of kernel evaluation);
* grid5: the height-five grid theorem (the k = 6 exact certificates in GridGen/Five/Small5/ and the
  k = 5 certificates in GridGen/Five/K5/,
  137,717 column types, and the dispatch modules);
* grid6: the height-six grid theorem (the k = 6 certificates in GridGen/Six/BitData/ and ExData/);
* outerplanar: full outerplanar 3-ECC and k-ECC for every k >= 3 with cut vertices (the Gibbs and
  exact certificates in Outerplanar/Full/);
* rest: every other claim, including any claim added to config.json later.

config.json stays the single source of truth; `rest` is its complement, so the union of the
shards is always all of config.json.

One more job, `thresholds`, is not a shard of config.json. It is a second, separate comparator run with
its own challenge (ChallengeThresholds.lean) and its own config, thresholds.json: the uniform thresholds for
graphs without K_{2,t}. For it this script copies thresholds.json unchanged. That config lists no
`definition_names`, because the comparator compares definitions listed there by type only.

Usage: python3 comparator/shard.py SHARD   (run from the repository root or from comparator/)
"""
import json
import os
import sys

SHARDS = {
    "grid3-three": [
        "ListColoring.ecc_boxProd_pathG_two_of_three",
    ],
    "k2n": [
        "SimpleGraph.TwoDegenerate.K2_26.not_eccAt_four",
        "SimpleGraph.TwoDegenerate.K2_25.eccAt_four",
        "SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_three_iff",
        "SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_four_iff",
        "SimpleGraph.TwoDegenerate.completeBipartite_two_eccAt_five_iff",
    ],
    "grid4": [
        "GridGen.Four.ecc_boxProd_pathG_three",
    ],
    "grid5": [
        "GridGen.Five.ecc_boxProd_pathG_four",
    ],
    "grid6": [
        "GridGen.Six.ecc_boxProd_pathG_five",
    ],
    "outerplanar": [
        "Outerplanar.Full.ecc_three_of_isDissection_full",
        "Outerplanar.ecc_of_blocks_of_three_le",
        "Outerplanar.ecc_of_not_K23",
    ],
}
ALL_SHARDS = list(SHARDS) + ["rest"]
# Separate configs, each with its own challenge and solution module.
SEPARATE = {"thresholds": "thresholds.json"}


def main() -> None:
    jobs = ALL_SHARDS + list(SEPARATE)
    if len(sys.argv) != 2 or sys.argv[1] not in jobs:
        sys.exit(f"usage: shard.py {{{','.join(jobs)}}}")
    shard = sys.argv[1]
    here = os.path.dirname(os.path.abspath(__file__))
    if shard in SEPARATE:
        with open(os.path.join(here, SEPARATE[shard])) as f:
            config = json.load(f)
        out = os.path.join(here, f"config.{shard}.json")
        with open(out, "w") as f:
            json.dump(config, f, indent=2)
            f.write("\n")
        print(f"{out}: all {len(config['theorem_names'])} claims of {SEPARATE[shard]}")
        return
    with open(os.path.join(here, "config.json")) as f:
        config = json.load(f)
    names = config["theorem_names"]
    for s, members in SHARDS.items():
        missing = [n for n in members if n not in names]
        if missing:
            sys.exit(f"shard {s}: not claimed in config.json: {missing}")
    if shard == "rest":
        taken = {n for members in SHARDS.values() for n in members}
        selected = [n for n in names if n not in taken]
    else:
        selected = [n for n in names if n in SHARDS[shard]]
    config["theorem_names"] = selected
    out = os.path.join(here, f"config.{shard}.json")
    with open(out, "w") as f:
        json.dump(config, f, indent=2)
        f.write("\n")
    print(f"{out}: {len(selected)} of {len(names)} claims")


if __name__ == "__main__":
    main()
