# Elevn track record

Updated 2026-12-31. Every number here is produced by scripts from public FPL data; nothing is edited by hand.

## Accuracy lab (advice saved before each deadline, scored after)

| GW | Teams | Real points (avg) | With Elevn's advice (avg) | Advice better / same / worse | Captain: advised vs chosen | Transfers: advised vs made | Projection error per player | Projection bias |
|---|---|---|---|---|---|---|---|---|
| 11 | 22 | 34.2 | 37.6 | 12 / 2 / 8 | 2.2 vs 2.2 | 4.0 vs 0.3 | 2.90 | +1.53 |
| 13 | 22 | 50.5 | 48.1 | 11 / 2 / 9 | 4.6 vs 6.6 | 5.1 vs 2.0 | 2.54 | +0.92 |
| 14 | 23 | 43.8 | 46.6 | 14 / 1 / 8 | 3.4 vs 4.5 | 5.4 vs -1.2 | 2.19 | +0.26 |
| 15 | 23 | 66.7 | 59.5 | 9 / 2 / 12 | 5.8 vs 8.4 | -5.8 vs -1.4 | 3.36 | -0.64 |
| 17 | 23 | 64.3 | 64.2 | 11 / 3 / 9 | 10.7 vs 9.8 | 2.7 vs 1.3 | 2.87 | -0.15 |
| 18 | 23 | 55.9 | 51.5 | 8 / 2 / 13 | 2.5 vs 3.9 | 2.5 vs 0.7 | 3.32 | -0.05 |

## How well it ranks (lab, per gameweek)

Rank correlation: how well the projections order players by real points (1 = perfect, 0 = no better than chance), over players projected at least 1 point. Top 5: real points of the five highest projections, next to the best five possible. Captain and transfer regret: points left on the table against the best choice in hindsight (lower is better). Error: average points off per player.

| GW | Players | Rank correlation | Top 5 projected (real pts) | Best possible 5 | Captain regret | Transfer regret | Error per player |
|---|---|---|---|---|---|---|---|
| 11 | 87 | 0.19 | 4.0 | 10.0 | 6.0 | 4.5 | 2.61 |
| 13 | 85 | 0.05 | 6.2 | 11.2 | 4.6 | 4.5 | 2.84 |
| 14 | 261 | 0.24 | 8.0 | 14.6 | 6.1 | 4.4 | 2.23 |
| 15 | 254 | 0.32 | 4.6 | 14.8 | 10.0 | 9.8 | 2.44 |
| 17 | 249 | 0.24 | 6.4 | 12.4 | 0.9 | 3.5 | 2.25 |
| 18 | 255 | 0.22 | 5.6 | 15.4 | 11.4 | 5.5 | 2.42 |

Corrections learned from these misses are only switched on after 6 weeks of out-of-sample testing show a gain with 90% confidence. Status: off (5 of 6 weeks tested). Scope: squad players / all players.

## Replay test (GW4–11, re-projected with only what was known before each deadline)

- Average error per player: **2.09 pts** (form alone: 2.24)
- Top 5 picks each week scored **5.2 pts** on average (top 5 by form: 4.7; best possible: 13.8)

| GW | Players | Error | Form-only error | Top 5 avg | Best top 5 | #1 pick (pts) |
|---|---|---|---|---|---|---|
| 4 | 254 | 2.38 | 2.62 | 5.0 | 15.0 | Palmer (5) |
| 5 | 276 | 2.19 | 2.43 | 6.6 | 15.4 | Bogle (5) |
| 6 | 296 | 2.25 | 2.31 | 6.4 | 13.8 | Saka (2) |
| 7 | 315 | 2.09 | 2.30 | 7.6 | 13.0 | De Cuyper (6) |
| 8 | 339 | 2.17 | 2.39 | 1.8 | 13.2 | De Cuyper (1) |
| 9 | 356 | 1.81 | 1.85 | 6.2 | 11.8 | N.Jackson (9) |
| 10 | 363 | 1.85 | 1.97 | 5.6 | 14.0 | De Cuyper (6) |
| 11 | 372 | 2.01 | 2.07 | 2.2 | 14.4 | De Cuyper (1) |

### Do projections come true?

| Projected | Players | Projected avg | Real avg |
|---|---|---|---|
| 0–1 | 550 | 0.50 | 1.23 |
| 1–2 | 406 | 1.50 | 1.79 |
| 2–3 | 544 | 2.52 | 2.48 |
| 3–4 | 614 | 3.48 | 3.15 |
| 4–5 | 330 | 4.39 | 3.93 |
| 5–6 | 108 | 5.36 | 4.78 |
| 6–8 | 18 | 6.52 | 4.94 |

Bias above 0 means projections were too high. The lab follows a fixed group of real FPL teams; no team ids or names are published.
