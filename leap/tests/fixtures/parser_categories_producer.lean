import Lean

declare_syntax_cat panel
syntax (name := panelA) "first_panel" : panel
syntax (name := panelB) "second_panel" : panel
syntax (name := readPanel) "[read_panel|" panel "]" : term

declare_syntax_cat chart
syntax (name := chartA) "first_chart" panel : chart
syntax (name := chartB) "second_chart" panel : chart
syntax (name := readChart) "[read_chart|" chart "]" : term

namespace Paint
scoped syntax (name := painted) "[painted|" chart "]" : term
end Paint
