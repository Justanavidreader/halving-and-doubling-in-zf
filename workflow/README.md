# Research workflow

The workflow separates two questions. Which mathematical problem is worth
pursuing next? What would actually settle it? The orchestrator and the
research root work in separate Codex chats. Both investigate the mathematics
and can challenge the other's approach.

## Where to start

- Read the [standing protocol](research_handover/instruments/general_standing_protocol.md)
  for the reasoning behind the workflow, including how to test a promising
  construction and recognize when further work would repeat a failed attempt.
- Use the [launch instructions](research_handover/00_START_HERE.md) to
  coordinate the [orchestrator](research_handover/HANDOFF_ORCHESTRATOR.md),
  the [research root](research_handover/ROOT_AGENT_BRIEF.md) and their delegates.
- [AGENTS.md](AGENTS.md) covers research inputs, delegation and record keeping.
  The [tooling notes](research_handover/TOOLING.md) cover computation and
  source access. Use computer algebra and experiments when helpful. While a
  calculation is pending, continue any work that can proceed independently.

## Project files

The shared instructions refer to files in the active project's `research/`
directory. The examples below come from [halving and doubling in ZF](../projects/halving-and-doubling-in-zf/).
The published records are edited excerpts. The prompts retain the filenames
used during the investigation.

| File | Purpose |
| --- | --- |
| [README.md](../projects/halving-and-doubling-in-zf/research/README.md) | Introduce the question and identify the authorized starting material. |
| [problem_fingerprint.md](../projects/halving-and-doubling-in-zf/research/problem_fingerprint.md) | Fix the quantifiers, hypotheses and criteria for a solution. |
| [PROMPTS.md](../projects/halving-and-doubling-in-zf/research/PROMPTS.md) | Show how the investigation was commissioned. |
| [RESEARCH.md](../projects/halving-and-doubling-in-zf/research/RESEARCH.md) | Keep the current mathematics and material corrections beside the affected claims. |
| [source_access_ledger.md](../projects/halving-and-doubling-in-zf/research/source_access_ledger.md) | Record which sources and passages were checked and what remains to verify. |

## Using the workflow for another problem

Name the active project in the assignment and give both chats the same
starting materials. Set out the problem and the scope of prior work in
that project's `research/` directory. Point the agents to the shared
[launch instructions](research_handover/00_START_HERE.md) and specify
which tools and sources are available.

For a blind attempt, start with the question and the allowed background.
The published research account for the example contains the solution.
Keep it separate until the comparison stage.

[Back to Mathematics with Codex](../README.md)
