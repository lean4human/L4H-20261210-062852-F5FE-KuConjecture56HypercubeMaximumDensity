import Mathlib

/-- A board point uses zero-based labels for the coordinates in the paper. -/
abbrev KuHypercube.Point (k d : ℕ) := Fin d → Fin k

/-- A full ordinary line uses a nonzero signed unit direction and stays inside the board. -/
def KuHypercube.ValidLine (k d : ℕ) (s v : Fin d → ℤ) : Prop :=
  (∃ i, v i ≠ 0) ∧ (∀ i, v i = -1 ∨ v i = 0 ∨ v i = 1) ∧
  ∀ t : Fin k, ∀ i, 1 ≤ s i + t.val * v i ∧ s i + t.val * v i ≤ k

def KuHypercube.OnLine {k d : ℕ} (a : KuHypercube.Point k d) (s v : Fin d → ℤ) : Prop :=
  ∃ t : Fin k, ∀ i, (a i).val + (1 : ℤ) = s i + t.val * v i

/-- A configuration leaves at least two points unselected on each full line. -/
noncomputable def KuHypercube.IsConfiguration {k d : ℕ}
    (S : Finset (KuHypercube.Point k d)) : Prop := by
  classical
  exact ∀ s v, KuHypercube.ValidLine k d s v →
    (S.filter (fun a => KuHypercube.OnLine a s v)).card ≤ k - 2

/-- Saturation means maximality under inclusion among configurations. -/
def KuHypercube.IsSaturated {k d : ℕ} (S : Finset (KuHypercube.Point k d)) : Prop :=
  KuHypercube.IsConfiguration S ∧
    ∀ T : Finset (KuHypercube.Point k d), KuHypercube.IsConfiguration T → S ⊆ T → T = S

/-- A saturated maximizer attains the conjectured real density. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ d : ℕ, 1 ≤ d →
    ∃ S : Finset (KuHypercube.Point k d), KuHypercube.IsSaturated S ∧
      (∀ T : Finset (KuHypercube.Point k d), KuHypercube.IsSaturated T → T.card ≤ S.card) ∧
      (S.card : ℝ) / (k : ℝ) ^ d = 1 - 2 / (k : ℝ)
