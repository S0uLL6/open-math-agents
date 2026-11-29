# Kernel replay of the second-specific ranges

The pinned sources are Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, and Lean 4.33.1. The registered parent is Git blob `033bc6e659b564e4bd5e06d47521c9ccd9e9cf11`.

The one-worker replay used one CPU and a hard address-space limit of 4,294,967,296 bytes. All 129 kernel decisions for the sparse stages and final cells took 51.5 seconds in one process. They establish 64 bounds for the maxima of residual subsets. The example with width 143 and residual size seven gives a lower bound of 142. The uniform numeric lemmas `allStages` and `allTop` use `propext`. The mathematical transfer and the search coverage theorem `collisionOfWidths` use `propext`, `Classical.choice`, and `Quot.sound`.

All 53 third-entry row theorems in this table were checked locally. Each reports just `propext`, `Classical.choice`, and `Quot.sound`. The reported source hash is the SHA-256 of the individual module from `width_search.py` before the audit command was appended. The run began to record peak RSS partway through the sequence; an empty cell denotes an unrecorded measurement.

| Second entry | Third entry | Lean seconds | Max RSS (KiB) | Generated module SHA-256 |
| ---: | ---: | ---: | ---: | --- |
| 143 | 142 | 0.8 |  | `1a346330700675ee5945d7c35163c238d2a987a537930a312f7b14b2540d54c1` |
| 144 | 141 | 1.0 |  | `0a4749c8084b7ff33721efdecc0bde42b6dd55b70a5ebd60162bf33dce73d89d` |
| 144 | 142 | 1.1 |  | `bc425fdcc7cb29cb959a3795afc3656102ec55f1fffc5e012e350824b2b4a4c4` |
| 144 | 143 | 1.4 |  | `242557b43327e8fc35332498372795efff0cff391ab41b8d84303ff0d4393c82` |
| 145 | 141 | 2.5 |  | `961fe5de9334bfc13ddb053319ed3f80c148d59cfb9b53a48153c34ea257c948` |
| 145 | 142 | 2.1 |  | `b98cc29268d1597893e13d27c8cf7a81f496e7ffcd62761ba266a184e149dd9a` |
| 145 | 143 | 2.5 |  | `0ae5c376c9c7a2e9f6e8ab6c8234b9071ce7dfc32af08c09ee111238ad005859` |
| 145 | 144 | 2.9 |  | `c79b1431fa004fc6b9f4ff0bc235431ae5f8f624f3f1ddd46195acb35ac99ce8` |
| 146 | 141 | 3.4 |  | `4780f9d454743bd4060fb44019218352ad7fce272b0a5cf8b028669555684c2d` |
| 146 | 142 | 3.6 |  | `ecfb4d158ceb5b1c3fdfe1ee1873c06f160a26784670103be6e8bff911dedd6c` |
| 146 | 143 | 4.5 |  | `3cdf0bf5f8bc03f5031119bdc5640e9dd1efd22c32583bf1bdd40aac7a553bce` |
| 146 | 144 | 4.2 |  | `cf0f58d433ec9da3c6a3f1908e2c04045269377cb059c796a90b22384d731ee4` |
| 146 | 145 | 5.0 |  | `8dac941c864c92efa7fae629b68c8e0673a60dbf1511b97af8f21e8cc88a8fb6` |
| 147 | 140 | 3.8 |  | `bb68254fd350870edc04d99ff1bec9abcd0d75ff47664f15615c1aded9b76eb8` |
| 147 | 141 | 4.1 |  | `aed552be90f9944a3e5ba739d2dc197a8f6c76ab4ff67786d38f7fd17fb6b7c7` |
| 147 | 142 | 5.0 |  | `bc40231e9ae0942c3d24ad32f947711926ef82238d66875da0fd17c72ebc297c` |
| 147 | 143 | 5.2 |  | `9e7c1ca5644a7c3035b90b0d0809c4a53597ba9001b5bf251c656ff0f1f5e96b` |
| 147 | 144 | 6.1 |  | `9ac8d8829180e30c60f7064b04fc561977a6aaaf9b95ba3f09c147406e307e85` |
| 147 | 145 | 5.7 |  | `c1b8edc07584a8e0b857fb2a0e02f7be8d43934321171b67fc5b3adeec998de7` |
| 147 | 146 | 7.8 |  | `ceb9f2ef32c5344b3a471f21095de7d6a6c33300ea26ba9e08b51770fec5ea2a` |
| 148 | 138 | 3.4 |  | `58ef18feeeb060f2566299d113be2b55d9b329ca379b6214612ffcf2e29c7123` |
| 148 | 139 | 4.7 |  | `fc394d8fc863d2718d03193d79cea3e1baba27ca080d511e9079a49e43f48ed2` |
| 148 | 140 | 4.6 |  | `80c38dc287dc2a609d74222a50c6fec4713484c3ef06a536fd372491c5f258d8` |
| 148 | 141 | 8.7 | 1025504 | `aadb4a4cc6371f836de75d628d703192952be990fc5aef6a42c0e85b75922b21` |
| 148 | 142 | 5.6 | 1000428 | `abe1d8424c78f2958785a031796d9d1f7dd89797b17bf3c1ff25e0f6948c0304` |
| 148 | 143 | 6.6 | 1001208 | `9bf4eb2e0409c8d78c3d58a8a25bcd66ffcd49567ef271f92800adbcdb5db399` |
| 148 | 144 | 7.3 | 1001428 | `16441d31d49936b81682872542ad2d115c1d5bcc895aaafba18bcdd55c51430e` |
| 148 | 145 | 7.6 | 1034376 | `af2e12fb44992606278766245e7bd97c34cac0634ca3d328b50c6a6641654117` |
| 148 | 146 | 8.1 | 1032956 | `90ecc7add29519baee3f100dda040ca14b1f9d9ae111ee3e670393b8f1868a2e` |
| 148 | 147 | 9.2 | 1036892 | `2a750318776945c086e0bdc220db661befc3c89ea9e9db93b1a00625078b94fa` |
| 149 | 138 | 4.3 | 1006144 | `d430806b376437c6ffa067f042a8cb00221df032edbd5602be6de34de5837a93` |
| 149 | 139 | 4.6 | 1002980 | `ccabe2cc088f2fbce9d715503d042bce25fd6a0a69c132520db42cb3424aabd2` |
| 149 | 140 | 5.7 | 1002576 | `14ad075055d25095f5da8199fe4e548e14fbb6ec1c9e8b84db206f9cae4fae83` |
| 149 | 141 | 5.8 | 1038396 | `d54eff6a88b22726c7ab85a81065b87bf9be9880aa1a4904b429620c50b6b9b1` |
| 149 | 142 | 6.6 | 1035376 | `0dab3e0999bc37febebc11d94eaaadd760830433954805b150aaae038b6d54b8` |
| 149 | 143 | 12.1 | 1031800 | `d370875316e523d777878024c697f1cae2db50cf43686bc572dc013fb13009eb` |
| 149 | 144 | 9.7 | 1032908 | `6f293ccbf9bf74b87e9fea47965ad879bc9347ec0b40f140d3f3af3e9dfbeb3f` |
| 149 | 145 | 10.5 | 1022292 | `2bd2a81be051cb977bd91a8f433a8179b60076da766976528656e0ceefae6291` |
| 149 | 146 | 11.2 | 1040700 | `c085d453fc1ad53555c51a4f98961b393aadbcfcc744d94b1e3878eee51a97fb` |
| 149 | 147 | 10.9 | 1038280 | `113c344203f5d895ac1cf770181876be792143b1cef69bb2b5e2be55ff628659` |
| 149 | 148 | 12.9 | 1038124 | `ddfea1385fd55baca9cab3848f6b398e28de521bc4acfca287de2563e11a746e` |
| 150 | 138 | 5.1 | 1034804 | `196a96083b54d01cbe0be309f6d8c31a5abbc0dd5e038073dfe6f25c6346db1b` |
| 150 | 139 | 6.0 | 1033964 | `d1e496992efe8822208bd608acbba04c82d79ed74857e275afa0cc28b713d777` |
| 150 | 140 | 6.3 | 1036660 | `cf62bcbe7a517ee497996eb302f13e28ec3ca182f98b181f9fe16d7b9a23f190` |
| 150 | 141 | 6.9 | 1037952 | `5ebd27c893a634fcf6da82be2f196a0f2daa0ef291456a9c531b27c41467425f` |
| 150 | 142 | 8.1 | 1037900 | `3a494172017ed62f967347b72112c4d4b6f1425a6d39784a77bcf0a3819967a6` |
| 150 | 143 | 9.3 | 1038524 | `0ebaa8da93c2034d023cbe553836906a3ca9ae96c6002ef74b10a8df50a3c7e0` |
| 150 | 144 | 11.4 | 1036208 | `06111aeb4befddabd3a3bdb10f648174edde607e1564ff74bd4e0eda128a4b12` |
| 150 | 145 | 20.0 | 1034700 | `bbc43e2f0733e3fd7749a9b881db08d3140d5a1085db5f4184a39b4b2b366131` |
| 150 | 146 | 13.0 | 1041680 | `41eeb37a9d7def77fceb74d9175678d27ff1fb6adc01b88d9cc87e5f6b3a3540` |
| 150 | 147 | 14.1 | 1034544 | `0bc5bfcff19e7a002227064b153736511144a37b6376683f2569b3c31832e6a0` |
| 150 | 148 | 14.8 | 1042104 | `af4328cde67089411a589f1c15b92643639c24962558f055e6b43f638989d306` |
| 150 | 149 | 15.8 | 1045860 | `4a25bfd244bfb18fbe40880648315a102123e828375f125acdaa632311d9ae36` |

The full candidate is blob `c6d1cdec82084119102885342b3481fe050e52a9`, SHA-256 `9415a28b346160fe3bb6a0e3a263a1d6c57d55a6680b8e1c1648e1dc1f36b036`. The official project linter accepts its exact target. The [fork audit](https://github.com/S0uLL6/open-math-agents/actions/runs/46300881116) returned `fault` before the candidate could compile. Its unchanged prerequisite `FormalConjectures/ErdosProblems/1.lean` hit the 4 GiB cgroup limit and exited 137.

The modular join of all 53 rows successfully checked the registered signature of `OMA.solution`. The axiom report is `propext`, `Classical.choice`, and `Quot.sound`. The isolated environment extracts the registered `H1` and `IsSumDistinctSet` declarations verbatim from the pinned sources.

A direct whole-file compilation of every declaration and every terminal kernel decision completed in 411.1 seconds with peak RSS 1510916 KiB. `IsolatedPublicExact.lean` uses an explicit Lean module header and the dependency-light pinned contract. All bytes following the original import were preserved (SHA-256 `157bf0d8add5a05ed639fd906bdc905de44c314039e95d25e2e2bc20fc477ca2`), and the exact registered signature and the three standard axioms were checked at the end.

The separate legacy-mode replay of the literal file reached the 4 GiB address-space limit after 31.8 seconds with 2,149,204 KiB peak RSS. The physical-memory-capped official run had already stopped earlier in the unchanged upstream prerequisite.

Lean also compiled the exact original blob `c6d1cdec82084119102885342b3481fe050e52a9`, without changing its import line or appending audit commands. The isolated setup enables module mode and synchronous elaboration (`Elab.async = false`) on one CPU. The kernel used 401.9 seconds and 1464500 KiB peak RSS. A second tiny auditing module used `import all` to check the root-qualified registered type and report the standard three axioms for `_private.WidthRawModuleBytes.0.OMA.solution`. The internal private name follows from applying module mode to an unchanged file that declares no public section. The formal target and the byte identity match the project candidate; the official parent imports differ as detailed above.
