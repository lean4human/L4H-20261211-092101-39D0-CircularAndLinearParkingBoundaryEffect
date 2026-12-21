import ParkingCircleCount

def circleRebuild (m : ℕ) (anchor : ℕ) : List ℕ → List ℕ
  | [] => [anchor]
  | gap :: rest => anchor :: circleRebuild m (liftCoordinate m anchor gap) rest

theorem circleRebuild_cons (m anchor : ℕ) (gaps : List ℕ) :
    ∃ tail, circleRebuild m anchor gaps = anchor :: tail := by
  cases gaps <;> exact ⟨_, rfl⟩

theorem circleRebuild_length (m anchor : ℕ) (gaps : List ℕ) :
    (circleRebuild m anchor gaps).length = gaps.length + 1 := by
  induction gaps generalizing anchor with
  | nil => rfl
  | cons gap rest ih => simp [circleRebuild, ih]

theorem circleRebuild_first (m anchor : ℕ) (gaps : List ℕ) :
    parkingFirst (circleRebuild m anchor gaps) = anchor := by
  obtain ⟨tail, he⟩ := circleRebuild_cons m anchor gaps
  rw [he]
  rfl

theorem circleRebuild_bound {m anchor : ℕ} (ha : anchor < m) (gaps : List ℕ) :
    ∀ b ∈ circleRebuild m anchor gaps, b < m := by
  induction gaps generalizing anchor with
  | nil => simpa [circleRebuild] using ha
  | cons gap rest ih =>
    intro b hb
    change b ∈ anchor :: circleRebuild m (liftCoordinate m anchor gap) rest at hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih (Nat.mod_lt _ (by omega)) b hb

theorem parkingGaps_length (m : ℕ) {picks : List ℕ} (hne : picks ≠ []) :
    (parkingGaps m picks).length + 1 = picks.length := by
  simp only [parkingGaps, parkingAdjacent, List.length_map, List.length_zip, List.length_tail]
  have hp : 0 < picks.length := List.length_pos_iff.mpr hne
  omega

theorem circleRebuild_gaps {m anchor : ℕ} (ha : anchor < m) {gaps : List ℕ}
    (hg : ∀ gap ∈ gaps, gap < m) :
    parkingGaps m (circleRebuild m anchor gaps) = gaps := by
  induction gaps generalizing anchor with
  | nil => rfl
  | cons gap rest ih =>
    let next := liftCoordinate m anchor gap
    have hn : next < m := Nat.mod_lt _ (by omega)
    have hc : cutCoordinate m anchor next = gap :=
      cut_lift_coordinate ha (hg _ (List.mem_cons_self ..))
    have hrec := ih hn (fun g h => hg g (List.mem_cons_of_mem _ h))
    obtain ⟨tail, htail⟩ := circleRebuild_cons m next rest
    change parkingGaps m (anchor :: circleRebuild m next rest) = gap :: rest
    rw [htail] at hrec ⊢
    change cutCoordinate m anchor next :: parkingGaps m (next :: tail) = gap :: rest
    rw [hc, hrec]

theorem circleRebuild_inverse {m : ℕ} {picks : List ℕ} (hne : picks ≠ [])
    (hp : ∀ a ∈ picks, a < m) :
    circleRebuild m (parkingFirst picks) (parkingGaps m picks) = picks := by
  induction picks with
  | nil => exact (hne rfl).elim
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons b rest =>
      have hab := lift_cut_coordinate (hp a (List.mem_cons_self ..))
        (hp b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      have hrec := ih (by simp) (fun c h => hp c (List.mem_cons_of_mem _ h))
      change circleRebuild m b (parkingGaps m (b :: rest)) = b :: rest at hrec
      change a :: circleRebuild m (liftCoordinate m a (cutCoordinate m a b))
        (parkingGaps m (b :: rest)) = a :: b :: rest
      rw [hab, hrec]

theorem parking_sum_add (d : ℕ) (slacks : List ℕ) :
    (slacks.map (fun a => a + d)).sum = slacks.sum + slacks.length * d := by
  induction slacks with
  | nil => simp
  | cons a tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]
    omega

theorem parking_sub_add_map {gaps : List ℕ} (d : ℕ) (hg : ∀ g ∈ gaps, d ≤ g) :
    ((gaps.map (fun g => g - d)).map (fun a => a + d)) = gaps := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (l := gaps)]
  apply List.map_congr_left
  intro a ha
  exact Nat.sub_add_cancel (hg a ha)

theorem parkingGaps_lower_bound {d : ℕ} {gaps : List ℕ} (hg : ∀ g ∈ gaps, d ≤ g) :
    gaps.length * d ≤ gaps.sum := by
  have h := parking_sum_add d (gaps.map (fun g => g - d))
  rw [parking_sub_add_map d hg, List.length_map] at h
  omega

theorem circleRowFamily_feasible {n k d : ℕ} (row : circleRowFamily n (k + 1) d) :
    (k + 1) * d ≤ n + 1 := by
  let picks := circlePicks row.val
  have hlen : (parkingGaps (n + 1) picks).length = k := by
    have h := parkingGaps_length (n + 1) (circlePicks_nonempty (Nat.zero_lt_succ k) row.val)
    change (parkingGaps (n + 1) picks).length + 1 = picks.length at h
    have hp : picks.length = k + 1 := by
      simp only [picks, circlePicks, List.length_map, List.length_ofFn]
    omega
  have h := parkingGaps_lower_bound row.2.1
  change (parkingGaps (n + 1) picks).length * d ≤ _ at h
  rw [hlen] at h
  have hsum := row.2.2
  rw [Nat.add_mul, Nat.one_mul]
  omega
