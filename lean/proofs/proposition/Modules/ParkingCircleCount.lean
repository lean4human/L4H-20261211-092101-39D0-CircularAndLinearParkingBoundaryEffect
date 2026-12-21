import ParkingCircleRuns

def circleRotateSpot {n : ℕ} (j : Fin (n + 1)) : Equiv.Perm (Fin (n + 1)) where
  toFun a := ⟨cutCoordinate (n + 1) j.val a.val, Nat.mod_lt _ (Nat.zero_lt_succ n)⟩
  invFun a := ⟨liftCoordinate (n + 1) j.val a.val, Nat.mod_lt _ (Nat.zero_lt_succ n)⟩
  left_inv a := Fin.ext (lift_cut_coordinate j.isLt a.isLt)
  right_inv a := Fin.ext (cut_lift_coordinate j.isLt a.isLt)

def circleRotate {n s : ℕ} (j : Fin (n + 1)) :
    Equiv.Perm (Fin n → Fin s → Fin (n + 1)) where
  toFun prefs i k := circleRotateSpot j (prefs i k)
  invFun prefs i k := (circleRotateSpot j).symm (prefs i k)
  left_inv prefs := by
    funext i k
    exact (circleRotateSpot j).left_inv (prefs i k)
  right_inv prefs := by
    funext i k
    exact (circleRotateSpot j).right_inv (prefs i k)

theorem circlePicks_rotate {n s : ℕ} (j : Fin (n + 1)) (prefs : Fin n → Fin s → Fin (n + 1))
    (i : Fin n) :
    circlePicks (circleRotate j prefs i) =
      (circlePicks (prefs i)).map (cutCoordinate (n + 1) j.val) := by
  simp only [circlePicks, List.map_ofFn]
  rfl

theorem circleRun_rotate {n s : ℕ} (hs : 0 < s) (j : Fin (n + 1))
    (prefs : Fin n → Fin s → Fin (n + 1)) :
    circleRun (circleRotate j prefs) =
      (circleRun prefs).map (Option.map (cutCoordinate (n + 1) j.val)) := by
  let queues := List.ofFn (fun i => circleAttempts (n + 1) (circlePicks (prefs i)))
  have hbound : ∀ row ∈ queues, ∀ a ∈ row, a < n + 1 := by
    intro row hrow
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hrow
    exact circleAttempts_bound (Nat.zero_lt_succ n) (circlePicks_bound (prefs i))
  have hrot : (queues.map (List.map (cutCoordinate (n + 1) j.val))) =
      List.ofFn (fun i => circleAttempts (n + 1) (circlePicks (circleRotate j prefs i))) := by
    simp only [queues, List.map_ofFn]
    congr 1
    funext i
    rw [circlePicks_rotate]
    exact cut_circleAttempts j.isLt (circlePicks_nonempty hs _) (circlePicks_bound (prefs i))
  change parkingRun _ = (parkingRun queues).map _
  rw [← hrot, parkingRun_map_cut j.isLt hbound]

theorem circleConditioned_rotate_iff {n s d : ℕ} (hs : 0 < s)
    (j : Fin (n + 1)) (prefs : Fin n → Fin s → Fin (n + 1)) :
    circleConditioned 0 d (circleRotate j prefs) ↔ circleConditioned j d prefs := by
  have hrows (i : Fin n) : circleAdmissible (n + 1) d (circlePicks (circleRotate j prefs i)) ↔
      circleAdmissible (n + 1) d (circlePicks (prefs i)) := by
    rw [circlePicks_rotate, circleAdmissible, circleAdmissible,
      circleGaps_rotate j.isLt (circlePicks_bound (prefs i))]
  have hzero : some 0 ∈ circleRun (circleRotate j prefs) ↔ some j.val ∈ circleRun prefs := by
    rw [circleRun_rotate hs j]
    constructor
    · intro hm
      obtain ⟨spot, hmem, he⟩ := List.mem_map.mp hm
      cases spot with
      | none => simp at he
      | some a =>
        have ha := (cut_coordinate_zero_iff j.isLt (circleRun_bound hmem)).1 (Option.some.inj he)
        exact ha ▸ hmem
    · intro h
      have hz := (cut_coordinate_zero_iff j.isLt j.isLt).2 rfl
      exact List.mem_map.mpr ⟨some j.val, h, by simp [hz]⟩
  unfold circleConditioned
  change (_ ∧ _ ∧ some 0 ∉ _) ↔ _
  simp only [hrows, hzero, circleRun_success hs]

def circleRowFamily (n s d : ℕ) :=
  {row : Fin s → Fin (n + 1) // circleAdmissible (n + 1) d (circlePicks row)}

def circleVacancyFamily {n : ℕ} (s d : ℕ) (j : Fin (n + 1)) :=
  {prefs : Fin n → Fin s → Fin (n + 1) // circleConditioned j d prefs}

theorem circleVacancyFamily_card_rotate {n s d : ℕ} (hs : 0 < s) (j : Fin (n + 1)) :
    Nat.card (circleVacancyFamily s d j) = Nat.card (circleVacancyFamily s d (0 : Fin (n + 1))) :=
  Nat.card_congr ((circleRotate j).subtypeEquiv (fun prefs => (circleConditioned_rotate_iff hs j prefs).symm))

def circleVacancyForget {n s d : ℕ} (x : Σ j : Fin (n + 1), circleVacancyFamily s d j) :
    Fin n → circleRowFamily n s d :=
  fun i => ⟨x.2.val i, x.2.2.1 i⟩

theorem circleVacancyForget_bijective {n s d : ℕ} (hs : 0 < s) :
    Function.Bijective (circleVacancyForget (n := n) (s := s) (d := d)) := by
  constructor
  · rintro ⟨j, prefs⟩ ⟨k, other⟩ he
    have hsame : prefs.val = other.val := by
      funext i
      exact congrArg Subtype.val (congrFun he i)
    have hj : j = k := by
      obtain ⟨vacancy, _, hu⟩ := circleRun_vacancy hs prefs.val
      exact (hu j prefs.2.2.2).trans (hu k (hsame ▸ other.2.2.2)).symm
    subst k
    congr 1
    exact Subtype.ext hsame
  · intro rows
    let prefs := fun i => (rows i).val
    obtain ⟨j, hj, _⟩ := circleRun_vacancy hs prefs
    refine ⟨⟨j, ⟨prefs, fun i => (rows i).2, circleRun_success hs _, hj⟩⟩, ?_⟩
    funext i
    exact Subtype.ext rfl

theorem circleCount_times_spots {n s d : ℕ} (hs : 0 < s) (j : Fin (n + 1)) :
    (n + 1) * Nat.card (circleVacancyFamily s d j) = (Nat.card (circleRowFamily n s d)) ^ n := by
  classical
  let vacFinite (k : Fin (n + 1)) : Finite (circleVacancyFamily s d k) := by
    unfold circleVacancyFamily
    infer_instance
  let rowFinite : Finite (circleRowFamily n s d) := by
    unfold circleRowFamily
    infer_instance
  have he := Nat.card_congr (Equiv.ofBijective _ (circleVacancyForget_bijective
    (n := n) (d := d) hs))
  rw [Nat.card_sigma, Nat.card_fun, Nat.card_fin] at he
  have hcard (k : Fin (n + 1)) :
      Nat.card (circleVacancyFamily s d k) = Nat.card (circleVacancyFamily s d j) :=
    (circleVacancyFamily_card_rotate hs k).trans (circleVacancyFamily_card_rotate hs j).symm
  simp_rw [hcard] at he
  simpa using he
