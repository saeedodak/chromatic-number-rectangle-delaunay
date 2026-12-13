import Lax191628.Chromatic
import Lax191628.LowerBound

namespace Lax191628Proofs
open Lax191628

theorem ofProper (h : LowerBound.Holds) : Chromatic.Bound := by
  obtain ⟨c, hc, n₀, hn⟩ := h
  refine ⟨c, hc, n₀, fun n hsize => ?_⟩
  obtain ⟨π, _, hπ⟩ := hn n hsize
  refine ⟨π, SimpleGraph.le_chromaticNumber_iff_coloring.mpr ?_⟩
  intro r f
  exact Nat.ceil_le.mpr (hπ r f (fun _ _ h => f.valid h))

/--
---
conclusion: Lax191628.Chromatic.chromatic
---
Every graph colouring separates each pair isolated by a rectangle.
Apply the bound on proper colourings and round up to the nearest integer.
-/
theorem chromatic : Chromatic.Bound := ofProper LowerBound.lowerBound

end Lax191628Proofs
