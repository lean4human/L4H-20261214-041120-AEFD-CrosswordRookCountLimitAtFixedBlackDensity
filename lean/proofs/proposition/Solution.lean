import Target

open Filter Topology

/-- The supremum subtracts the cost of the separating lines at the source size.
The remaining boundary cost tends to zero for each fixed source size. -/
theorem Crossword.limit_of_transfer (A : ℕ → Prop) (a c : ℕ → ℝ) (d : ℕ → ℕ → ℝ)
    (ha : ∃ K, ∀ i, A i → a i - c i ≤ K)
    (hc : Tendsto c atTop (𝓝 0))
    (hd : ∀ i, A i → Tendsto (d i) atTop (𝓝 0))
    (ht : ∀ i, A i → ∀ n, A n → a i - c i - d i n ≤ a n) :
    ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → A n → |a n - L| < ε := by
  classical
  by_cases hs : ∃ i, A i
  · let S := {x : ℝ | ∃ i, A i ∧ x = a i - c i}
    have hne : S.Nonempty := by
      obtain ⟨i, hi⟩ := hs
      exact ⟨_, i, hi, rfl⟩
    have hb : BddAbove S := by
      obtain ⟨K, hK⟩ := ha
      refine ⟨K, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      exact hK i hi
    refine ⟨sSup S, fun ε he => ?_⟩
    obtain ⟨_, ⟨i, hi, rfl⟩, hnear⟩ :=
      exists_lt_of_lt_csSup hne (show sSup S - ε / 2 < sSup S by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hc.eventually (gt_mem_nhds he)).and
      ((hd i hi).eventually (gt_mem_nhds (half_pos he))))
    refine ⟨N, fun n hn hnA => ?_⟩
    have hu : a n - c n ≤ sSup S := le_csSup hb ⟨n, hnA, rfl⟩
    obtain ⟨hc', hd'⟩ := hN n hn
    have hl := ht i hi n hnA
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · exact ⟨0, fun _ _ => ⟨0, fun n _ hn => (hs ⟨n, hn⟩).elim⟩⟩

open Crossword

/-- Number of optimal tiles affordable after paying for every separator. -/
def Crossword.copies (s n b B : ℕ) : ℕ :=
  (B - (n^2 - (n / (s + 1))^2 * s^2)) / b

theorem Crossword.outside_le (s n : ℕ) :
    ((n^2 - (n / (s+1))^2 * s^2 : ℕ) : ℝ) ≤
      2 * n * ((n : ℝ) / (s+1) + s) := by
  let q := n / (s+1)
  have hq : q * (s+1) ≤ n := Nat.div_mul_le_self _ _
  have hr : n ≤ q * (s+1) + s := by
    have := Nat.mod_add_div n (s+1)
    have hm := Nat.mod_lt n (show 0 < s+1 by omega)
    rw [Nat.mul_comm (s+1)] at this
    change n ≤ n / (s+1) * (s+1) + s
    omega
  have hqs : q * s ≤ n := by nlinarith
  have hsq : q^2 * s^2 ≤ n^2 := by rw [← mul_pow]; gcongr
  have h1 : (q : ℝ) * (s+1) ≤ n := by exact_mod_cast hq
  have h2 : (n : ℝ) ≤ q * ((s : ℝ)+1) + s := by exact_mod_cast hr
  have h3 : (q : ℝ) * s ≤ n := by exact_mod_cast hqs
  have h4 : (q : ℝ) ≤ n / ((s : ℝ)+1) := (le_div_iff₀ (by positivity)).2 h1
  rw [Nat.cast_sub hsq]
  push_cast
  change (n : ℝ)^2 - (q : ℝ)^2 * (s : ℝ)^2 ≤ _
  have h5 : (n : ℝ) - q*s ≤ (n : ℝ)/(s+1) + s := by linarith
  calc
    _ = ((n : ℝ) - q*s) * (n + q*s) := by ring
    _ ≤ ((n : ℝ)/(s+1) + s) * (2*n) := by
      apply mul_le_mul h5 (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

theorem Crossword.copies_area {s n b B : ℕ} {k : ℝ}
    (hk : 0 < k) (hb : (b : ℝ) = k * s^2) (hB : (B : ℝ) = k * n^2)
    (hbp : 0 < b) :
    (n : ℝ)^2 - copies s n b B * (s : ℝ)^2 ≤
      2 * n * ((n : ℝ) / (s+1) + s) / k + (s : ℝ)^2 := by
  let S := n^2 - (n / (s+1))^2 * s^2
  have h : B ≤ S + (copies s n b B + 1) * b := by
    have hh := Nat.mod_add_div (B-S) b
    have hm := Nat.mod_lt (B-S) hbp
    rw [Nat.mul_comm b] at hh
    rw [Nat.add_mul, Nat.one_mul]
    change B ≤ S + ((B-S)/b*b+b)
    omega
  have h' : (B : ℝ) ≤ S + ((copies s n b B : ℝ)+1) * b := by exact_mod_cast h
  rw [hb, hB] at h'
  have hS : (S : ℝ) ≤ 2 * n * ((n : ℝ)/(s+1) + s) := outside_le s n
  rw [← sub_le_iff_le_add, le_div_iff₀ hk]
  linarith

noncomputable def Crossword.rate (M : ℕ → ℕ) (n : ℕ) := Real.log (M n) / (n : ℝ)^2

theorem Crossword.rate_bounds {M : ℕ → ℕ} {s : ℕ} (hs : 0 < s)
    (h : 0 < M s ∧ M s ≤ 2^(s^2)) :
    0 ≤ rate M s ∧ rate M s ≤ 1 := by
  have hp : (1 : ℝ) ≤ M s := by exact_mod_cast h.1
  have hu : (M s : ℝ) ≤ 2^(s^2) := by exact_mod_cast h.2
  have hl := Real.log_le_log (show (0 : ℝ) < M s by linarith) hu
  rw [Real.log_pow, Nat.cast_pow] at hl
  refine ⟨div_nonneg (Real.log_nonneg hp) (sq_nonneg _), ?_⟩
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (s : ℝ)^2)).2
  have ht : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (s : ℝ))]

theorem Crossword.rate_transfer {M : ℕ → ℕ} {s n b B : ℕ} {k : ℝ}
    (hs : 0 < s) (hn : 0 < n) (hk : 0 < k)
    (hb : (b : ℝ) = k * s^2) (hB : (B : ℝ) = k * n^2)
    (hm : 0 < M s ∧ M s ≤ 2^(s^2))
    (hpow : M s ^ copies s n b B ≤ M n) :
    rate M s - 2 / k / (s+1) -
      (2 / k * s / n + ((s : ℝ) / n)^2) ≤ rate M n := by
  have hbp : 0 < b := by
    have : (0 : ℝ) < b := hb.symm ▸ (by positivity : 0 < k * (s : ℝ)^2)
    exact_mod_cast this
  have h := copies_area hk hb hB hbp
  let t := copies s n b B
  have hct : (M s : ℝ) ^ t ≤ M n := by exact_mod_cast hpow
  have hp : (0 : ℝ) < M s := by exact_mod_cast hm.1
  have hl := Real.log_le_log (by positivity) hct
  rw [Real.log_pow] at hl
  have hl' : rate M s * (s : ℝ)^2 = Real.log (M s) := div_mul_cancel₀ _ (by positivity)
  obtain ⟨h0,h1⟩ := rate_bounds hs hm
  let E := 2 * n * ((n : ℝ) / (s+1) + s) / k + (s : ℝ)^2
  have hA : rate M s * ((n : ℝ)^2 - t * (s : ℝ)^2) ≤ E :=
    (mul_le_mul_of_nonneg_left h h0).trans (mul_le_of_le_one_left (by positivity) h1)
  have he : (2 / k / ((s : ℝ)+1) +
      (2 / k * s / n + ((s : ℝ) / n)^2)) * (n : ℝ)^2 = E := by
    unfold E
    field_simp
    ring
  apply (le_div_iff₀ (show 0 < (n : ℝ)^2 by positivity)).2
  linarith only [hA, he, hl, congrArg (fun x : ℝ => (t : ℝ) * x) hl']

theorem Crossword.converge_of_packing {M : ℕ → ℕ} {A : ℕ → Prop} {k : ℝ}
    (hk : 0 < k)
    (hsize : ∀ n, A n → 0 < n)
    (hbound : ∀ n, A n → 0 < M n ∧ M n ≤ 2^(n^2))
    (hpack : ∀ s, A s → ∀ n, A n → ∃ b B : ℕ,
      (b : ℝ) = k * s^2 ∧ (B : ℝ) = k * n^2 ∧ M s ^ copies s n b B ≤ M n) :
    ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → A n → |rate M n - L| < ε := by
  apply limit_of_transfer A (rate M) (fun s => 2 / k / (s+1))
    (fun s n => 2 / k * s / n + ((s : ℝ) / n)^2)
  · refine ⟨1, fun i hi => ?_⟩
    exact (sub_le_self _ (by positivity)).trans (rate_bounds (hsize i hi) (hbound i hi)).2
  · exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  · intro i _
    have ht : Tendsto (fun n : ℕ => (i : ℝ) / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht' : Tendsto (fun n : ℕ => 2 / k * i / n) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa using ht'.add (ht.pow 2)
  · intro s hs n hn
    obtain ⟨b,B,hb,hB,h⟩ := hpack s hs n hn
    exact rate_transfer (hsize s hs) (hsize n hn) hk hb hB (hbound s hs) h

abbrev Crossword.Cell (n : ℕ) := Fin n × Fin n
abbrev Crossword.Grid (n : ℕ) := Finset (Cell n)

def Crossword.across {n : ℕ} (black : Grid n) (p q : Cell n) : Prop :=
  p.1 = q.1 ∧
    (∀ j : Fin n, min p.2 q.2 ≤ j → j ≤ max p.2 q.2 → (p.1, j) ∉ black)

def Crossword.down {n : ℕ} (black : Grid n) (p q : Cell n) : Prop :=
  p.2 = q.2 ∧
    (∀ i : Fin n, min p.1 q.1 ≤ i → i ≤ max p.1 q.1 → (i, p.2) ∉ black)

def Crossword.complete {n : ℕ} (black rooks : Grid n) : Prop :=
  (∀ r ∈ rooks, r ∉ black) ∧
    (∀ p : Cell n, p ∉ black → ∃! r : Cell n, r ∈ rooks ∧ across black p r) ∧
    (∀ p : Cell n, p ∉ black → ∃! r : Cell n, r ∈ rooks ∧ down black p r)

noncomputable def Crossword.placements {n : ℕ} (black : Grid n) : Finset (Grid n) := by
  classical
  exact Finset.univ.powerset.filter (complete black)

@[simp] theorem Crossword.mem_placements {n : ℕ} {B R : Grid n} :
    R ∈ placements B ↔ complete B R := by
  classical
  simp [placements]

theorem Crossword.placement_bound {n : ℕ} (B : Grid n) : (placements B).card ≤ 2^(n^2) := by
  classical
  have h := Finset.card_filter_le (Finset.univ : Grid n).powerset (complete B)
  simpa [placements, pow_two] using h

theorem Crossword.white_bound (n : ℕ) : (placements (∅ : Grid n)).card ≤ n^n := by
  classical
  let P := placements (∅ : Grid n)
  have hrow : ∀ R : ↥P, ∀ i : Fin n, ∃ j : Fin n, ∀ k : Fin n, (i,k) ∈ R.val ↔ k = j := by
    intro R i
    have hc : complete ∅ R.val := mem_placements.mp R.property
    obtain ⟨⟨r,j⟩, ⟨hr, hrj⟩, hu⟩ := hc.2.1 (i,i) (by simp)
    have hir : i = r := hrj.1
    subst r
    refine ⟨j, fun k => ⟨fun hk => ?_, ?_⟩⟩
    · exact congrArg Prod.snd (hu (i,k) ⟨hk, rfl, by simp⟩)
    · rintro rfl
      exact hr
  choose f hf using hrow
  have hinj : Function.Injective f := by
    intro R S h
    apply Subtype.ext
    ext ⟨i,j⟩
    rw [hf R i j, hf S i j, h]
  have h := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin] at h
  exact h

theorem Crossword.white_limit (M : ℕ → ℕ) (hm : ∀ n, 0 < n → 0 < M n ∧ M n ≤ n^n) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n → 0 < n → |rate M n - 0| < ε := by
  have hlim : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  intro ε hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε))
  refine ⟨N, fun n hn hn' => ?_⟩
  obtain ⟨hp,hu⟩ := hm n hn'
  have h1 : (1 : ℝ) ≤ M n := by exact_mod_cast hp
  have h2 : (M n : ℝ) ≤ (n : ℝ)^n := by exact_mod_cast hu
  have hl := Real.log_le_log (show (0 : ℝ) < M n by linarith) h2
  rw [Real.log_pow] at hl
  rw [sub_zero, abs_of_nonneg (show 0 ≤ rate M n from
    div_nonneg (Real.log_nonneg h1) (sq_nonneg _))]
  refine lt_of_le_of_lt ?_ (hN n hn)
  calc
    rate M n ≤ ((n : ℝ) * Real.log n) / (n : ℝ)^2 :=
      div_le_div_of_nonneg_right hl (sq_nonneg _)
    _ = Real.log n / (n : ℝ) := by field_simp

/-- Fill in order of increasing distance from the diagonal, as suggested
in the target registry's nonvacuity argument. Ties may be broken freely. -/
theorem Crossword.initial_cells {n w : ℕ} (hw : w ≤ n^2) (f : Cell n → ℕ) :
    ∃ W : Grid n, W.card = w ∧ ∀ p ∈ W, ∀ q, f q < f p → q ∈ W := by
  classical
  induction w with
  | zero => exact ⟨∅, rfl, by simp⟩
  | succ w ih =>
    obtain ⟨W,hW,hclosed⟩ := ih (by omega)
    have hc : Wᶜ.card = n^2 - w := by
      rw [Finset.card_compl, hW]
      simp [pow_two]
    have hn : Wᶜ.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p,hp,hmin⟩ := Finset.exists_min_image Wᶜ f hn
    refine ⟨insert p W, by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hp), hW], ?_⟩
    intro x hx y hy
    refine Finset.mem_insert_of_mem ?_
    rcases Finset.mem_insert.mp hx with rfl | hx
    · by_contra h
      exact (not_lt.mpr (hmin y (Finset.mem_compl.mpr h))) hy
    · exact hclosed x hx y hy

theorem Crossword.filler {n b : ℕ} (hb : b ≤ n^2) :
    ∃ B : Grid n, B.card = b ∧ 0 < (placements B).card := by
  classical
  let f : Cell n → ℕ := fun p => (p.1.val - p.2.val) + (p.2.val - p.1.val)
  obtain ⟨W, hw, hclosed⟩ := initial_cells (Nat.sub_le (n^2) b) f
  let D := W.filter (fun p => p.1 = p.2)
  have hrow : ∀ p ∈ W, ∀ j, min p.2 p.1 ≤ j → j ≤ max p.2 p.1 → (p.1,j) ∈ W := by
    rintro ⟨i,k⟩ hp j hlo hhi
    by_cases h : j = k
    · subst j
      exact hp
    apply hclosed _ hp
    simp only [min_le_iff, le_max_iff] at hlo hhi
    simp only [f]
    omega
  have hcol : ∀ p ∈ W, ∀ i, min p.1 p.2 ≤ i → i ≤ max p.1 p.2 → (i,p.2) ∈ W := by
    rintro ⟨j,k⟩ hp i hlo hhi
    by_cases h : i = j
    · subst i
      exact hp
    apply hclosed _ hp
    simp only [min_le_iff, le_max_iff] at hlo hhi
    simp only [f]
    omega
  refine ⟨Wᶜ, ?_, Finset.card_pos.mpr ⟨D, mem_placements.mpr ?_⟩⟩
  · rw [Finset.card_compl, hw]
    simp only [Fintype.card_prod, Fintype.card_fin, ← pow_two]
    omega
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · simpa using (Finset.mem_filter.mp hp).1
  · have h : p ∈ W := by simpa using hp
    have hx := hrow p h
    refine ⟨(p.1,p.1), ⟨Finset.mem_filter.mpr ⟨hx _ (min_le_right _ _) (le_max_right _ _),rfl⟩,
      rfl, fun j hj hk => by simpa using hx j hj hk⟩, ?_⟩
    rintro ⟨i,j⟩ ⟨hd,he⟩
    have h1 : p.1 = i := he.1
    have h2 : i = j := (Finset.mem_filter.mp hd).2
    exact Prod.ext h1.symm (h2.symm.trans h1.symm)
  · have h : p ∈ W := by simpa using hp
    have hx := hcol p h
    refine ⟨(p.2,p.2), ⟨Finset.mem_filter.mpr ⟨hx _ (min_le_right _ _) (le_max_right _ _),rfl⟩,
      rfl, fun i hi hk => by simpa using hx i hi hk⟩, ?_⟩
    rintro ⟨i,j⟩ ⟨hd,he⟩
    have h1 : p.2 = j := he.1
    have h2 : i = j := (Finset.mem_filter.mp hd).2
    exact Prod.ext (h2.trans h1.symm) h1.symm

def Crossword.Adm (κ : ℚ) (n : ℕ) : Prop :=
  0 < n ∧ ∃ b : ℕ, b ≤ n^2 ∧ (b : ℚ) = κ * (n : ℚ)^2

def Crossword.Maximizes (κ : ℚ) (n m : ℕ) : Prop :=
  (∃ B : Grid n, (B.card : ℚ) = κ * (n : ℚ)^2 ∧ (placements B).card = m) ∧
  (∀ B : Grid n, (B.card : ℚ) = κ * (n : ℚ)^2 → (placements B).card ≤ m)

theorem Crossword.maximum_exists {κ : ℚ} {n : ℕ} (h : Adm κ n) :
    ∃ m, 0 < m ∧ Maximizes κ n m := by
  classical
  obtain ⟨_,b,hb,he⟩ := h
  obtain ⟨B,hB,hp⟩ := filler hb
  let G := (Finset.univ : Finset (Grid n)).filter
    (fun D => (D.card : ℚ) = κ * (n : ℚ)^2)
  have hm : B ∈ G := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hB]⟩
  obtain ⟨D,hD,hmax⟩ := Finset.exists_max_image G (fun E => (placements E).card) ⟨B,hm⟩
  exact ⟨_, lt_of_lt_of_le hp (hmax B hm), ⟨D,(Finset.mem_filter.mp hD).2,rfl⟩,
    fun E hE => hmax E (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hE⟩)⟩

def Crossword.Packing : Prop :=
  ∀ {κ : ℚ}, 0 < κ → κ ≤ 1 →
  ∀ {s n b B m M : ℕ}, 0 < s → 0 < n →
  (b : ℚ) = κ * (s : ℚ)^2 → (B : ℚ) = κ * (n : ℚ)^2 →
  Maximizes κ s m → Maximizes κ n M → m ^ copies s n b B ≤ M

theorem Crossword.solve_of_packing (pack : Packing) : wishpool_target_prop := by
  classical
  unfold wishpool_target_prop
  dsimp only
  intro κ hκ hk
  have hex : ∀ n, ∃ m, Adm κ n → 0 < m ∧ Maximizes κ n m := by
    intro n
    by_cases hn : Adm κ n
    · obtain ⟨m,hm⟩ := maximum_exists hn
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun h => (hn h).elim⟩
  choose M hM using hex
  have lim : ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n, N ≤ n →
      Adm κ n → |rate M n - L| < ε := by
    rcases hκ.eq_or_lt with he | hp
    · subst κ
      have hw : ∀ n, 0 < n → 0 < M n ∧ M n ≤ n^n := by
        intro n hn
        obtain ⟨hpos,⟨B,hB,hcard⟩,_⟩ := hM n ⟨hn,0,Nat.zero_le _,by simp⟩
        have h0 : B = ∅ := by simpa using hB
        rw [← hcard, h0]
        exact ⟨by rw [← hcard,h0] at hpos; exact hpos, white_bound n⟩
      refine ⟨0,fun ε hε => ?_⟩
      obtain ⟨N,hN⟩ := white_limit M hw ε hε
      exact ⟨N,fun n hn h => hN n hn h.1⟩
    · apply converge_of_packing (k := (κ : ℝ)) (by exact_mod_cast hp) (fun _ h => h.1)
      · intro n hn
        obtain ⟨hpos,⟨B,_,hc⟩,_⟩ := hM n hn
        exact ⟨hpos,hc ▸ placement_bound B⟩
      · intro s hs n hn
        obtain ⟨b,_,hb⟩ := hs.2
        obtain ⟨B,_,hB⟩ := hn.2
        exact ⟨b,B,by exact_mod_cast hb,by exact_mod_cast hB,
          pack hp hk hs.1 hn.1 hb hB (hM s hs).2 (hM n hn).2⟩
  obtain ⟨L,hL⟩ := lim
  refine ⟨L,fun ε hε => ?_⟩
  obtain ⟨N,hN⟩ := hL ε hε
  refine ⟨N,fun n hn hn' hb => ?_⟩
  have ha : Adm κ n := ⟨hn',hb⟩
  refine ⟨M n,(hM n ha).1,?_,hN n hn ha⟩
  obtain ⟨⟨B,hB,hc⟩,hu⟩ := (hM n ha).2
  constructor
  · refine ⟨B,hB,Eq.trans ?_ hc⟩
    apply congrArg Finset.card
    ext R
    rw [mem_placements, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mpr (Finset.subset_univ R),h⟩⟩
  · intro D hD
    refine le_trans (Finset.card_le_card ?_) (hu D hD)
    intro R hR
    exact mem_placements.mpr (Finset.mem_filter.mp hR).2


variable {s n q : ℕ} (h : q * (s+1) ≤ n)

def Crossword.line (i : Fin q) (a : Fin s) : Fin n :=
  ⟨i.val * (s+1) + a.val, by
    have := (Nat.mul_le_mul_right (s+1) i.isLt).trans h
    rw [Nat.succ_mul] at this
    omega⟩

def Crossword.barrier (i : Fin q) : Fin n :=
  ⟨i.val * (s+1) + s, by
    have := (Nat.mul_le_mul_right (s+1) i.isLt).trans h
    rw [Nat.succ_mul] at this
    omega⟩

theorem Crossword.before_gap (i : Fin q) (a : Fin s) :
    line h i a < barrier h i := Nat.add_lt_add_left a.isLt _

theorem Crossword.after_gap {i j : Fin q} (hij : i < j) (a : Fin s) :
    barrier h i < line h j a := by
  have hm := Nat.mul_le_mul_right (s+1) (show i.val + 1 ≤ j.val from hij)
  rw [Nat.add_mul, Nat.one_mul] at hm
  change i.val * (s+1) + s < j.val * (s+1) + a.val
  omega

theorem Crossword.gap_empty (i j : Fin q) (a : Fin s) : line h j a ≠ barrier h i := by
  rcases lt_or_ge i j with hij | hij
  · exact (after_gap h hij a).ne'
  have hm := Nat.mul_le_mul_right (s+1) (show j.val ≤ i.val from hij)
  apply ne_of_lt
  change j.val * (s+1) + a.val < i.val * (s+1) + s
  omega

theorem Crossword.line_inj {i j : Fin q} {a b : Fin s} (e : line h i a = line h j b) :
    i = j ∧ a = b := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((lt_trans (before_gap h i a) (after_gap h hij b)).ne e).elim
  · subst j
    exact ⟨rfl, Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))⟩
  · exact ((lt_trans (before_gap h j b) (after_gap h hij a)).ne e.symm).elim

theorem Crossword.line_mono (i : Fin q) : StrictMono (line h i) :=
  fun _ _ hab => Nat.add_lt_add_left hab _

theorem Crossword.segment (F : Fin n → Prop) (hf : ∀ i, ¬ F (barrier h i))
    (i j : Fin q) (a b : Fin s) :
    (∀ z, min (line h i a) (line h j b) ≤ z →
      z ≤ max (line h i a) (line h j b) → F z) ↔
    i = j ∧ ∀ x, min a b ≤ x → x ≤ max a b → F (line h i x) := by
  constructor
  · intro hall
    have eq : i = j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hf i (hall _ ((min_le_left _ _).trans (before_gap h i a).le)
          ((after_gap h hij b).le.trans (le_max_right _ _)))).elim
      · exact hij
      · exact (hf j (hall _ ((min_le_right _ _).trans (before_gap h j b).le)
          ((after_gap h hij a).le.trans (le_max_left _ _)))).elim
    subst j
    have hm := (line_mono h i).monotone
    rw [← hm.map_min, ← hm.map_max] at hall
    exact ⟨rfl, fun x hx hy => hall _ (hm hx) (hm hy)⟩
  · rintro ⟨rfl,hall⟩ z h1 h2
    have hm := (line_mono h i).monotone
    rw [← hm.map_min] at h1
    rw [← hm.map_max] at h2
    change i.val * (s+1) + (min a b).val ≤ z.val at h1
    change z.val ≤ i.val * (s+1) + (max a b).val at h2
    let x : Fin s := ⟨z.val - i.val * (s+1), by have := (max a b).isLt; omega⟩
    have he : line h i x = z := by
      apply Fin.ext
      change i.val * (s+1) + (z.val - i.val * (s+1)) = z.val
      omega
    rw [← he]
    apply hall
    · change (min a b).val ≤ z.val - i.val * (s+1)
      omega
    · change z.val - i.val * (s+1) ≤ (max a b).val
      omega

def Crossword.place (i : Cell q) (p : Cell s) : Cell n :=
  (line h i.1 p.1, line h i.2 p.2)

theorem Crossword.place_inj {i j : Cell q} {p r : Cell s} (e : place h i p = place h j r) :
    i = j ∧ p = r := by
  obtain ⟨h1,h2⟩ := line_inj h (show line h i.1 p.1 = line h j.1 r.1 from congrArg Prod.fst e)
  obtain ⟨h3,h4⟩ := line_inj h (show line h i.2 p.2 = line h j.2 r.2 from congrArg Prod.snd e)
  exact ⟨Prod.ext h1 h3, Prod.ext h2 h4⟩

def Crossword.mosaic (X : Cell q → Grid s) : Grid n :=
  Finset.univ.biUnion (fun i => (X i).image (place h i))

theorem Crossword.mosaic_iff (X : Cell q → Grid s) (p : Cell n) :
    p ∈ mosaic h X ↔ ∃ i, ∃ a ∈ X i, place h i a = p := by
  simp [mosaic]

@[simp] theorem Crossword.mosaic_at (X : Cell q → Grid s) (i : Cell q) (a : Cell s) :
    place h i a ∈ mosaic h X ↔ a ∈ X i := by
  rw [mosaic_iff]
  constructor
  · rintro ⟨j,b,hb,he⟩
    obtain ⟨rfl,rfl⟩ := place_inj h he
    exact hb
  · exact fun ha => ⟨i,a,ha,rfl⟩

theorem Crossword.mosaic_card (X : Cell q → Grid s) :
    (mosaic h X).card = ∑ i, (X i).card := by
  unfold mosaic
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => Finset.card_image_of_injective _ ?_
    exact fun _ _ he => (place_inj h he).2
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp ha
    obtain ⟨r,_,hr⟩ := Finset.mem_image.mp hb
    exact hij (place_inj h (hp.trans hr.symm)).1

def Crossword.board (B : Cell q → Grid s) : Grid n :=
  (mosaic h (fun i => (B i)ᶜ))ᶜ

@[simp] theorem Crossword.white_at (B : Cell q → Grid s) (i : Cell q) (p : Cell s) :
    place h i p ∉ board h B ↔ p ∉ B i := by
  simp [board]

theorem Crossword.white_cell {B : Cell q → Grid s} {z : Cell n} (hz : z ∉ board h B) :
    ∃ i, ∃ a ∉ B i, place h i a = z := by
  simpa only [board, Finset.mem_compl, not_not, mosaic_iff] using hz

theorem Crossword.across_place (B : Cell q → Grid s) (i j : Cell q) (p r : Cell s) :
    across (board h B) (place h i p) (place h j r) ↔ i = j ∧ across (B i) p r := by
  let F : Fin n → Prop := fun z => (line h i.1 p.1,z) ∉ board h B
  have hf : ∀ k, ¬ F (barrier h k) := by
    intro k hk
    obtain ⟨l,x,_,he⟩ := white_cell h hk
    exact gap_empty h k l.2 x.2 (congrArg Prod.snd he)
  change line h i.1 p.1 = line h j.1 r.1 ∧
    (∀ z, min (line h i.2 p.2) (line h j.2 r.2) ≤ z →
      z ≤ max (line h i.2 p.2) (line h j.2 r.2) → F z) ↔ _
  rw [segment h F hf]
  have hw (z : Fin s) : F (line h i.2 z) ↔ (p.1,z) ∉ B i := white_at h B i (p.1,z)
  simp only [hw]
  constructor
  · rintro ⟨he,h2,hw'⟩
    obtain ⟨h1,hp⟩ := line_inj h he
    exact ⟨Prod.ext h1 h2,hp,hw'⟩
  · rintro ⟨rfl,hp,hw'⟩
    exact ⟨congrArg (line h i.1) hp,rfl,hw'⟩

theorem Crossword.down_place (B : Cell q → Grid s) (i j : Cell q) (p r : Cell s) :
    down (board h B) (place h i p) (place h j r) ↔ i = j ∧ down (B i) p r := by
  let F : Fin n → Prop := fun z => (z,line h i.2 p.2) ∉ board h B
  have hf : ∀ k, ¬ F (barrier h k) := by
    intro k hk
    obtain ⟨l,x,_,he⟩ := white_cell h hk
    exact gap_empty h k l.1 x.1 (congrArg Prod.fst he)
  change line h i.2 p.2 = line h j.2 r.2 ∧
    (∀ z, min (line h i.1 p.1) (line h j.1 r.1) ≤ z →
      z ≤ max (line h i.1 p.1) (line h j.1 r.1) → F z) ↔ _
  rw [segment h F hf]
  have hw (z : Fin s) : F (line h i.1 z) ↔ (z,p.2) ∉ B i := white_at h B i (z,p.2)
  simp only [hw]
  constructor
  · rintro ⟨he,h1,hw'⟩
    obtain ⟨h2,hp⟩ := line_inj h he
    exact ⟨Prod.ext h1 h2,hp,hw'⟩
  · rintro ⟨rfl,hp,hw'⟩
    exact ⟨congrArg (line h i.2) hp,rfl,hw'⟩

theorem Crossword.lift_word (R : Cell q → Grid s) (i : Cell q)
    (localWord : Cell s → Prop) (globalWord : Cell n → Prop)
    (hw : ∀ j r, globalWord (place h j r) ↔ i = j ∧ localWord r)
    (he : ∃! r, r ∈ R i ∧ localWord r) :
    ∃! r, r ∈ mosaic h R ∧ globalWord r := by
  obtain ⟨r,⟨hr,hrw⟩,hu⟩ := he
  refine ⟨place h i r, ⟨(mosaic_at h R i r).mpr hr, (hw i r).mpr ⟨rfl,hrw⟩⟩, ?_⟩
  rintro z ⟨hz,hzw⟩
  obtain ⟨j,x,hx,rfl⟩ := (mosaic_iff h R z).mp hz
  obtain ⟨rfl,hxw⟩ := (hw j x).mp hzw
  exact congrArg (place h i) (hu x ⟨hx,hxw⟩)

theorem Crossword.lift_placement (B R : Cell q → Grid s) (hc : ∀ i, complete (B i) (R i)) :
    complete (board h B) (mosaic h R) := by
  refine ⟨?_,?_,?_⟩
  · intro z hz
    obtain ⟨i,p,hp,rfl⟩ := (mosaic_iff h R z).mp hz
    exact (white_at h B i p).mpr ((hc i).1 p hp)
  · intro z hz
    obtain ⟨i,p,hp,rfl⟩ := white_cell h hz
    exact lift_word h R i (across (B i) p) _ (fun j r => across_place h B i j p r)
      ((hc i).2.1 p hp)
  · intro z hz
    obtain ⟨i,p,hp,rfl⟩ := white_cell h hz
    exact lift_word h R i (down (B i) p) _ (fun j r => down_place h B i j p r)
      ((hc i).2.2 p hp)

theorem Crossword.independent_tiles (B : Cell q → Grid s) :
    (∏ i, (placements (B i)).card) ≤ (placements (board h B)).card := by
  classical
  let f : (∀ i, ↥(placements (B i))) → ↥(placements (board h B)) :=
    fun R => ⟨mosaic h (fun i => (R i).val), mem_placements.mpr
      (lift_placement h B _ (fun i => mem_placements.mp (R i).property))⟩
  have hinj : Function.Injective f := by
    intro R S he
    have hh : mosaic h (fun i => (R i).val) = mosaic h (fun i => (S i).val) :=
      congrArg Subtype.val he
    funext i
    apply Subtype.ext
    ext p
    rw [← mosaic_at h (fun j => (R j).val) i p, hh, mosaic_at]
  have ht := Fintype.card_le_of_injective f hinj
  simpa only [Fintype.card_pi, Fintype.card_coe] using ht

/-- Spend b black cells on each optimal tile until fewer than b remain.
One correction tile and all-white tiles can absorb the remaining budget. -/
theorem Crossword.allocate {s q b m : ℕ} (A : Grid s) (ha : A.card = b)
    (hm : (placements A).card = m) (hb : 0 < b)
    (T : Finset (Cell q)) (D : ℕ) (hd : D ≤ T.card * b) :
    ∃ X : Cell q → Grid s, (∑ i ∈ T, (X i).card) = D ∧
      m ^ (D / b) ≤ ∏ i ∈ T, (placements (X i)).card := by
  classical
  induction T using Finset.induction_on generalizing D with
  | empty =>
    simp only [Finset.card_empty, zero_mul, Nat.le_zero] at hd
    exact ⟨fun _ => ∅, by simp [hd]⟩
  | @insert i T hi ih =>
    rw [Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul] at hd
    obtain ⟨Y,hy,hp⟩ := ih (D-b) (by omega)
    have step (U : Grid s) (hu : U.card + (D-b) = D)
        (hc : m^(D/b) ≤ (placements U).card * m^((D-b)/b)) :
        ∃ X : Cell q → Grid s, (∑ j ∈ insert i T, (X j).card) = D ∧
          m ^ (D / b) ≤ ∏ j ∈ insert i T, (placements (X j)).card := by
      let X := Function.update Y i U
      have hx : X i = U := Function.update_self _ _ _
      have hxt : ∀ j ∈ T, X j = Y j := fun j hj =>
        Function.update_of_ne (by rintro rfl; contradiction) _ _
      refine ⟨X,?_,?_⟩
      · have hsum : (∑ j ∈ T, (X j).card) = ∑ j ∈ T, (Y j).card :=
          Finset.sum_congr rfl (fun j hj => by rw [hxt j hj])
        rw [Finset.sum_insert hi, hx, hsum, hy]
        exact hu
      · rw [Finset.prod_insert hi, hx]
        have hprod : (∏ j ∈ T, (placements (X j)).card) = ∏ j ∈ T, (placements (Y j)).card :=
          Finset.prod_congr rfl (fun j hj => by rw [hxt j hj])
        rw [hprod]
        exact hc.trans (Nat.mul_le_mul_left _ hp)
    by_cases he : b ≤ D
    · apply step A (by omega)
      have heq : D / b = (D-b)/b + 1 := by
        have hh := Nat.add_div_right (D-b) hb
        rwa [Nat.sub_add_cancel he] at hh
      rw [heq, hm, pow_succ']
    · have hbs : b ≤ s^2 := by
        rw [← ha]
        simpa [pow_two] using Finset.card_le_univ A
      obtain ⟨U,hu,hp'⟩ := filler (show D ≤ s^2 by omega)
      apply step U (by omega)
      rw [Nat.div_eq_of_lt (by omega : D < b), Nat.sub_eq_zero_of_le (by omega : D ≤ b)]
      simpa using hp'

theorem Crossword.board_card {s n q : ℕ} (h : q * (s+1) ≤ n) (X : Cell q → Grid s) :
    (board h X).card = n^2 - q^2 * s^2 + ∑ i, (X i).card := by
  have harea : q^2 * s^2 ≤ n^2 := by
    have hqs : q*s ≤ n := by nlinarith
    rw [← mul_pow]
    gcongr
  have hc : (∑ i, ((X i)ᶜ).card) + (∑ i, (X i).card) = q^2 * s^2 := by
    rw [← Finset.sum_add_distrib]
    simp [Finset.card_compl_add_card, pow_two]
  unfold board
  rw [Finset.card_compl, mosaic_card]
  have hcard : Fintype.card (Cell n) = n^2 := by simp [pow_two]
  rw [hcard]
  omega

theorem Crossword.packing : Packing := by
  intro κ hk hk1 s n b B m M hs hn hb hB hsmall hbig
  obtain ⟨A,ha,hm⟩ := hsmall.1
  have ha' : A.card = b := by exact_mod_cast ha.trans hb.symm
  have hbp : 0 < b := by
    have : 0 < (b : ℚ) := by rw [hb]; positivity
    exact_mod_cast this
  let q := n / (s+1)
  have h : q * (s+1) ≤ n := Nat.div_mul_le_self _ _
  have hqs : q*s ≤ n := by nlinarith
  have harea : q^2*s^2 ≤ n^2 := by rw [← mul_pow]; gcongr
  let S := n^2 - q^2*s^2
  by_cases hS : S ≤ B
  · have hcap : B - S ≤ q^2 * b := by
      have hq' : (q : ℚ)^2 * (s : ℚ)^2 ≤ (n : ℚ)^2 := by exact_mod_cast harea
      have hc : (B : ℚ) ≤ S + (q : ℚ)^2 * b := by
        unfold S
        rw [Nat.cast_sub harea, hB, hb]
        push_cast
        nlinarith [mul_nonneg (sub_nonneg.mpr hk1) (sub_nonneg.mpr hq')]
      have : B ≤ S + q^2 * b := by exact_mod_cast hc
      omega
    obtain ⟨X,hx,hp⟩ := allocate A ha' hm hbp (Finset.univ : Finset (Cell q)) (B-S)
      (by simpa [pow_two] using hcap)
    have hcard : (board h X).card = B := by
      rw [board_card,hx]
      exact Nat.add_sub_of_le hS
    exact hp.trans ((independent_tiles h X).trans (hbig.2 _ (by rwa [hcard])))
  · have hbn : B ≤ n^2 := by
      have : (B : ℚ) ≤ (n : ℚ)^2 := by rw [hB]; exact mul_le_of_le_one_left (sq_nonneg _) hk1
      exact_mod_cast this
    obtain ⟨U,hu,hp⟩ := filler hbn
    have hz : copies s n b B = 0 := by
      change (B - S)/b = 0
      rw [Nat.sub_eq_zero_of_le (by omega : B ≤ S), Nat.zero_div]
    rw [hz,pow_zero]
    exact le_trans hp (hbig.2 U (by rwa [hu]))

theorem wishpool_solution : wishpool_target_prop :=
  Crossword.solve_of_packing Crossword.packing
