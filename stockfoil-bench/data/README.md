# Eg-walker Paper Editing Traces

These seven gzip-compressed JSON traces are vendored verbatim from the
[Eg-walker paper datasets](https://github.com/josephg/egwalker-paper/tree/master/datasets)
accompanying:

> Joseph Gentle and Martin Kleppmann. *Collaborative Text Editing with Eg-walker: Better, Faster, Smaller.*
> 20th European Conference on Computer Systems (EuroSys), March 2025.
> doi:10.1145/3689031.3696076

They are redistributed under the **Creative Commons CC-BY 4.0** license (see the
upstream `josephg/egwalker-paper` and `josephg/editing-traces` repositories
for full provenance).

## Trace Statistics

| File | Regime | Raw `txns` | Commits in `stockfoil-bench` | Patches | Merges | Max Parents | Agents | Final Text (bytes) |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `S1.json.gz` | Sequential (`automerge-paper ×3`) | 1 | 166,296 (1/patch) | 166,296 | 0 | 1 | 1 | 314,556 |
| `S2.json.gz` | Sequential (`seph-blog1 ×3`) | 1 | 67,620 (1/patch) | 67,620 | 0 | 1 | 1 | 170,307 |
| `S3.json.gz` | Sequential (`egwalker ×1`) | 1 | 84,635 (1/patch) | 84,635 | 0 | 1 | 1 | 122,323 |
| `C1.json.gz` | Concurrent (`friendsforever ×25`) | 93,151 | 93,151 | 146,075 | 56,450 | 2 | 2 | 534,050 |
| `C2.json.gz` | Concurrent (`clownschool ×25`) | 134,476 | 134,476 | 160,700 | 90,700 | 2 | 3 | 528,700 |
| `A1.json.gz` | Async Git (`Node.js node.cc`) | 955 | 955 | 53,622 | 46 | 3 | 204 | 38,142 |
| `A2.json.gz` | Async Git (`Git Makefile ×2`) | 3,210 | 3,210 | 31,912 | 1,532 | 9 | 375 | 227,352 |

Note: `dt export-trace` coalesces sequential single-author runs (`S1`–`S3`) into
a single JSON transaction containing all patches. `stockfoil-bench` expands
single-transaction sequential traces into a linear chain of one commit per patch
so they represent realistic interactive editing histories.
