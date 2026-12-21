import Target

theorem BlockSkeleton.mass_pos (t : BlockSkeleton) : 0 < mass t := by
  induction t with
  | leaf w hw => exact hw
  | fork l r hl hr => exact add_pos hl hr

theorem BlockSkeleton.gain_nonpos (t : BlockSkeleton)
    (h : mass t ≤ 6 / 7) : gain t ≤ 0 := by
  induction t with
  | leaf w hw => exact le_rfl
  | fork l r hl hr =>
    change mass l + mass r ≤ 6 / 7 at h
    have hlp := l.mass_pos
    have hrp := r.mass_pos
    have hfactor : 7 * (mass l + mass r) - 6 ≤ 0 := by linarith
    have hG : G (mass l) (mass r) ≤ 0 := by
      unfold G
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hfactor
    change gain l + gain r + G (mass l) (mass r) ≤ 0
    linarith [hl (by linarith), hr (by linarith)]

theorem BlockSkeleton.root_gain_improves (x : ℝ) (hx : 0 < x) (hhalf : x ≤ 1 / 2) :
    ∃ e : ℝ, 0 < e ∧ e < x ∧
      G x (1 - x) < G (x - e) (1 - x) + G e (1 - e) := by
  -- Move a small part of the lighter mass to a new root leaf.
  let e := x ^ 2 / 8
  let y := 1 - x
  let d := 1 - 2 * x
  have he : 0 < e := by dsimp [e]; positivity
  have hex : e < x := by
    have h := mul_pos hx (show 0 < 8 - x by linarith)
    dsimp [e]
    nlinarith
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy' : 0 ≤ 1 - y := by dsimp [y]; linarith
  have hd : 0 ≤ d := by dsimp [d]; linarith
  have hd' : 0 ≤ 1 - d := by dsimp [d]; linarith
  have hxd : 0 ≤ 1 - 2 * x * d := by
    have hp := mul_nonneg (show 0 ≤ 2 * x by positivity) hd'
    linarith
  have hleading : 0 < 4 * x ^ 2 - 14 * e := by
    dsimp [e]
    nlinarith [sq_pos_of_pos hx]
  have htail : 0 ≤ 7 - 4 * e - 7 * x := by linarith
  have hk : 0 ≤ 34 - 28 * x := by linarith
  have hhalf' : 0 ≤ 1 / 2 - x := by linarith
  refine ⟨e, he, hex, ?_⟩
  change G x y < G (x - e) y + G e (1 - e)
  -- Group the polynomial difference into one positive term and three nonnegative terms.
  have hdiff :
      G (x - e) y + G e (1 - e) - G x y =
        e * (4 * x ^ 2 - 14 * e) +
        e * x ^ 2 * (1 / 2 - x) * (34 - 28 * x) +
        e ^ 2 * (9 * (1 - y) + y * (x + 2 * (1 - d) + 7 * (1 - 2 * x * d) + 7 * d ^ 2)) +
        e ^ 3 * ((7 - 4 * e - 7 * x) + (1 - y) * (1 + 7 * x) + 14 * y * d + 7 * e * y) := by
    unfold G
    dsimp only [y, d]
    ring
  have hpos : 0 < G (x - e) y + G e (1 - e) - G x y := by
    rw [hdiff]
    positivity
  exact sub_pos.mp hpos

theorem BlockSkeleton.improve_fork (l r : BlockSkeleton)
    (hm : mass l + mass r = 1) (h : mass l ≤ mass r) :
    ∃ u : BlockSkeleton, mass u = 1 ∧
      gain l + gain r + G (mass l) (mass r) < gain u := by
  let x := mass l
  have hx : 0 < x := l.mass_pos
  have hhalf : x ≤ 1 / 2 := by change mass l ≤ 1 / 2; linarith
  obtain ⟨e, he, hex, hG⟩ := root_gain_improves x hx hhalf
  have hr : mass r = 1 - x := by dsimp [x]; linarith
  have hsmall : gain l ≤ 0 := l.gain_nonpos (by change x ≤ 6 / 7; linarith)
  refine ⟨.fork (.leaf e he) (.fork (.leaf (x - e) (sub_pos.mpr hex)) r), ?_, ?_⟩
  · simp only [mass]
    linarith
  · change gain l + gain r + G x (mass r) <
      0 + (0 + gain r + G (x - e) (mass r)) + G e (x - e + mass r)
    rw [hr]
    have hsum : x - e + (1 - x) = 1 - e := by ring
    rw [hsum]
    linarith

theorem wishpool_solution : wishpool_target_prop := by
  intro t ht
  suffices h : ∃ u : BlockSkeleton, mass u = 1 ∧ gain t < gain u by
    obtain ⟨u, hu, hgu⟩ := h
    exact ⟨u, hu, by unfold score; linarith⟩
  cases t with
  | leaf w hw =>
    refine ⟨.fork (.leaf (1 / 4) (by norm_num)) (.leaf (3 / 4) (by norm_num)), ?_, ?_⟩
    · norm_num [mass]
    · norm_num [gain, mass, G]
  | fork l r =>
    change mass l + mass r = 1 at ht
    change ∃ u : BlockSkeleton, mass u = 1 ∧
      gain l + gain r + G (mass l) (mass r) < gain u
    rcases le_total (mass l) (mass r) with h | h
    · exact BlockSkeleton.improve_fork l r ht h
    · obtain ⟨u, hu, hg⟩ := BlockSkeleton.improve_fork r l (by linarith) h
      have hcomm : G (mass l) (mass r) = G (mass r) (mass l) := by unfold G; ring
      exact ⟨u, hu, by rw [hcomm]; linarith⟩
