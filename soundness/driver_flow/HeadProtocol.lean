import HeadProgram

namespace Omega.DriverFlow.HeadProgram

private def intended : Case → List Event × Exit
  | .application => ([.push], .descend)
  | .variable | .sort | .pi | .lambda | .opaque => ([], .unwind)
  | .missing => ([], .refused)
  | .delta => ([.consume, .instantiate], .descend)
  | .deltaBudget | .betaBudget => ([.consume], .refused)
  | .deltaRemap => ([.consume, .instantiate], .refused)
  | .empty => ([], .returned)
  | .beta => ([.consume, .substitute], .descend)
  | .neutral => ([.replace], .unwind)

theorem checked_routes (c : Case) : route c = intended c := by cases c <;> rfl

#print axioms checked_routes
end Omega.DriverFlow.HeadProgram
