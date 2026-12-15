# Project entry points

The archives have 17 top-level `Main` or `Main2` modules. These files collect project imports. They can differ from the entry points used to check individual statements. For instance, project 06 imports the two parts on Mordell and Serre in `Main` and the Vojta statement in `Main2`.

One unusual case is [the Zilber–Pink project](https://math.mit.edu/~drew/alpoge-anon-claude/project-zilber-pink/index.html). Its original `Main` imports `P.M59412` and concludes an abc inequality for every positive real ε with an unspecified constant. [Follow the ordinary abc argument](OrdinaryAbc.md) from its three estimates through the final contradiction. For the explicit rational abc bound, use [the project 11 statement wrapper](../Statements/AbcInequalityRationalsProved.lean).

The reading edition keeps project roots separate using directory names such as `project_06` so Lean can distinguish multiple files named `Main`. Use the [coverage table](../STATUS.md) to find the correct wrapper for a particular result.
