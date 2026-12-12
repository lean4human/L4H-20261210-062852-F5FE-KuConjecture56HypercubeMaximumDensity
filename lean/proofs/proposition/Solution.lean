-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.Combinatorics.Geometry.KuNearLineRefutation

private theorem kuNoNinePoints (S : Finset KuGeometry.P)
    (hS : KuGeometry.Config S) (hCard : S.card = 9) : False := by
  classical
  have projectionInjective (i j axis : Fin 3)
      (cover : ∀ t : Fin 3, t ≠ axis → t = i ∨ t = j) :
      Set.InjOn (fun a : KuGeometry.P => (a i, a j)) S := by
    intro a ha b hb he
    apply hS a ha b hb
    apply KuGeometry.axis_common a b axis
    intro t ht
    rcases cover t ht with rfl | rfl
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he
  have liftPair (i j axis : Fin 3)
      (cover : ∀ t : Fin 3, t ≠ axis → t = i ∨ t = j)
      (x y : Fin 3) : ∃ a ∈ S, a i = x ∧ a j = y := by
    have full : S.image (fun a : KuGeometry.P => (a i, a j)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn (projectionInjective i j axis cover), hCard]
      decide
    have hmem : (x, y) ∈ S.image (fun a : KuGeometry.P => (a i, a j)) := by
      rw [full]
      exact Finset.mem_univ _
    obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hmem
    exact ⟨a, ha, congrArg Prod.fst he, congrArg Prod.snd he⟩
  have differentY {p q : KuGeometry.P} (hp : p ∈ S) (hq : q ∈ S)
      (hz : p 2 = q 2) (hx : p 0 ≠ q 0) : p 1 ≠ q 1 := by
    intro hy
    have injectiveYZ := projectionInjective 1 2 0 (by decide)
    have he : p = q := injectiveYZ hp hq (Prod.ext hy hz)
    exact hx (congrFun he 0)

  -- Find one point in each outer row at the height of the point above (1, 1).
  obtain ⟨m, hm, hm₀, hm₁⟩ := liftPair 0 1 2 (by decide) 1 1
  obtain ⟨a, ha, ha₀, ha₂⟩ := liftPair 0 2 1 (by decide) 0 (m 2)
  obtain ⟨b, hb, hb₀, hb₂⟩ := liftPair 0 2 1 (by decide) 2 (m 2)
  have hz : a 2 = b 2 := ha₂.trans hb₂.symm
  have hx : a 0 ≠ b 0 := by
    rw [ha₀, hb₀]
    decide
  have ha₁ : a 1 ≠ 1 := by
    simpa only [hm₁] using differentY ha hm ha₂ (by
      rw [ha₀, hm₀]
      decide)
  have hb₁ : b 1 ≠ 1 := by
    simpa only [hm₁] using differentY hb hm hb₂ (by
      rw [hb₀, hm₀]
      decide)
  have hy : a 1 ≠ b 1 := differentY ha hb hz hx

  -- Distinct outer columns put the two points at opposite corners.
  have corners : ∀ x y : Fin 3, x ≠ 1 → y ≠ 1 → x ≠ y →
      ((0 : Fin 3) = x ∧ (2 : Fin 3) = y) ∨
      ((0 : Fin 3).val + x.val = 2 ∧ (2 : Fin 3).val + y.val = 2) := by
    decide
  have diagonal : (a 0 = a 1 ∧ b 0 = b 1) ∨
      ((a 0).val + (a 1).val = 2 ∧ (b 0).val + (b 1).val = 2) := by
    simpa only [ha₀, hb₀] using corners (a 1) (b 1) ha₁ hb₁ hy
  exact hx (congrFun (hS a ha b hb (KuGeometry.diag_common a b hz diagonal)) 0)

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨S, hSat, _, hDensity⟩ := h 3 (by decide) 3 (by decide)
  have hConfig : KuGeometry.GConfig S := hSat.1
  have hCard : (S.card : ℝ) = 9 := by
    norm_num at hDensity
    linarith only [hDensity]
  exact kuNoNinePoints S ((KuGeometry.gconfig_33_iff S).mp hConfig) (by exact_mod_cast hCard)
