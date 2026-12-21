import Mathlib.Analysis.Real.Sqrt

def G (x y : ℝ) := x*y*(x-y)^2*(7*(x+y)-6)
inductive BlockSkeleton where
  | leaf (w : ℝ) (hw : 0<w)
  | fork (l r : BlockSkeleton)

def mass : BlockSkeleton → ℝ
  | .leaf w _ => w
  | .fork l r => mass l + mass r

def gain : BlockSkeleton → ℝ
  | .leaf _ _ => 0
  | .fork l r => gain l + gain r + G (mass l) (mass r)

noncomputable def score (t : BlockSkeleton) := 1/7 + 10/7*gain t

def wishpool_target_prop : Prop :=
  ∀ t : BlockSkeleton, mass t = 1 → ∃ u : BlockSkeleton, mass u = 1 ∧ score t < score u
