module

public import Problems.BuchananDepth2NTKCurves.Statement

@[expose] public noncomputable section
namespace BuchananDepth2NTKCurves

def point (a b t : ℝ) : Ambient 4 :=
  !₂[a * Real.cos t, a * Real.sin t, b * Real.cos (2*t), b * Real.sin (2*t)]

end BuchananDepth2NTKCurves
