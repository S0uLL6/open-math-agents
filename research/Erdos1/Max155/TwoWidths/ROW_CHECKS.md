# Kernel replay of the second-specific ranges

Lean 4.33.1 checked the mathematical rank transfer and all 64 numerical lower bounds. The 129 kernel decisions for the sparse stages and final cells took 51.5 seconds in one local Lean process. The test at width 143 and residual size seven checked the actual theorem that the maximum of any such subset must be at least 142. `collisionOfWidths` combined the range arguments with `widthCtx`. The numerical stage lemmas use `propext`. The mathematical implications and the individual search rows below use `propext`, `Classical.choice`, and `Quot.sound`.

The local replay used one CPU, `lean -j1`, and a hard 4 GiB address-space limit. The local worker paused after these ten rows on 29 November at 19:25 UTC to allow the official fork audit to run. The source hash is SHA-256 of the individual module emitted by `width_search.py` before adding the `#print axioms` command. The single-file exact proof is blob `c6d1cdec82084119102885342b3481fe050e52a9`, SHA-256 `9415a28b346160fe3bb6a0e3a263a1d6c57d55a6680b8e1c1648e1dc1f36b036`. An official adjudication of that full file is still pending.

| Second entry | Third entry | Lean seconds | Generated module SHA-256 |
| ---: | ---: | ---: | --- |
| 143 | 142 | 0.8 | `1a346330700675ee5945d7c35163c238d2a987a537930a312f7b14b2540d54c1` |
| 144 | 141 | 1.0 | `0a4749c8084b7ff33721efdecc0bde42b6dd55b70a5ebd60162bf33dce73d89d` |
| 144 | 142 | 1.1 | `bc425fdcc7cb29cb959a3795afc3656102ec55f1fffc5e012e350824b2b4a4c4` |
| 144 | 143 | 1.4 | `242557b43327e8fc35332498372795efff0cff391ab41b8d84303ff0d4393c82` |
| 145 | 141 | 2.5 | `961fe5de9334bfc13ddb053319ed3f80c148d59cfb9b53a48153c34ea257c948` |
| 145 | 142 | 2.1 | `b98cc29268d1597893e13d27c8cf7a81f496e7ffcd62761ba266a184e149dd9a` |
| 145 | 143 | 2.5 | `0ae5c376c9c7a2e9f6e8ab6c8234b9071ce7dfc32af08c09ee111238ad005859` |
| 145 | 144 | 2.9 | `c79b1431fa004fc6b9f4ff0bc235431ae5f8f624f3f1ddd46195acb35ac99ce8` |
| 146 | 141 | 3.4 | `4780f9d454743bd4060fb44019218352ad7fce272b0a5cf8b028669555684c2d` |
| 146 | 142 | 3.6 | `ecfb4d158ceb5b1c3fdfe1ee1873c06f160a26784670103be6e8bff911dedd6c` |
