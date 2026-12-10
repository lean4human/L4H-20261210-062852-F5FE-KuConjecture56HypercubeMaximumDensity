-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Geometry.KuNearLineRefutation

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨S, hS, hMax, hDensity⟩ := h 3 (by decide) 3 (by decide)
  let M := Classical.choose (KuGeometry.density_maximum_attained 3 3)
  have hM := Classical.choose_spec (KuGeometry.density_maximum_attained 3 3)
  have hCard : S.card = M.card := le_antisymm (hM.2 S hS) (hMax M hM.1)
  have he : KuGeometry.density 3 3 = 1 - 2 / (3 : ℝ) := by
    change (M.card : ℝ) / (3 : ℝ) ^ (3 : ℕ) = 1 - 2 / (3 : ℝ)
    rw [← hCard]
    exact hDensity
  have hi := KuGeometry.exact_real_event
  norm_num at he
  linarith
