import Target
import RangeHinges

theorem wishpool_solution : wishpool_target_prop := by
  intro ι S hn s c M _ bound
  exact Hinge.finish s c hn M bound
