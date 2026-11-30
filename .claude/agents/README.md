# Project agents

These Claude Code subagents come from [The Agency](https://github.com/msitarzewski/agency-agents) (MIT licence), commit `8ae6164`, picked for the kind of work Elevn needs. The prompts are unchanged. The only edits: `name` is a lowercase slug, so Claude Code can call the agent by it, and `color` uses a colour Claude Code knows.

| Agent | Use it for |
|---|---|
| `frontend-developer` | Extension, userscript and in-page UI work |
| `ux-architect` | Layout and CSS structure, implementation guidance |
| `accessibility-auditor` | WCAG checks on Elevn's panels and charts |
| `data-visualization-engineer` | Calibration chart, price radar, rank swing and other charts |
| `code-reviewer` | Reviewing a change before release |
| `minimal-change-engineer` | Tight, scoped fixes without spreading changes |
| `reality-checker` | Saying no until a release has evidence it works |
| `performance-benchmarker` | Load time and runtime cost on top of the FPL site |
| `api-tester` | FPL, FotMob, ESPN and Premier League feed checks (`race/`) |
| `model-qa` | Checking projections, calibration and the track record (`lab/`) |
| `mobile-release-engineer` | Android APK signing and release steps |
| `devops-automator` | GitHub Actions (`.github/workflows/`) |

Ask for one by name, e.g. "use the model-qa agent to audit lab/calib.json". To add more, copy files from the upstream repo and apply the same two frontmatter changes.
