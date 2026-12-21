import CutRows

def circlePicks {n s : ℕ} (row : Fin s → Fin (n + 1)) : List ℕ :=
  (List.ofFn row).map Fin.val

def streetPicks {n s : ℕ} (row : Fin s → Fin n) : List ℕ :=
  (List.ofFn row).map (fun p => p.val + 1)

def circleRun {n s : ℕ} (prefs : Fin n → Fin s → Fin (n + 1)) : List (Option ℕ) :=
  parkingRun (List.ofFn (fun i => circleAttempts (n + 1) (circlePicks (prefs i))))

def streetRun {n s : ℕ} (prefs : Fin n → Fin s → Fin n) : List (Option ℕ) :=
  parkingRun (List.ofFn (fun i => streetAttempts (n + 1) (streetPicks (prefs i))))

def circleConditioned {n s : ℕ} (j : Fin (n + 1)) (d : ℕ)
    (prefs : Fin n → Fin s → Fin (n + 1)) : Prop :=
  (∀ i, circleAdmissible (n + 1) d (circlePicks (prefs i))) ∧
    none ∉ circleRun prefs ∧ some j.val ∉ circleRun prefs

def streetSuccess {n s : ℕ} (d : ℕ) (prefs : Fin n → Fin s → Fin n) : Prop :=
  (∀ i, streetAdmissible d (streetPicks (prefs i))) ∧ none ∉ streetRun prefs

def streetFits {n s : ℕ} (d : ℕ) (prefs : Fin n → Fin s → Fin n) : Prop :=
  ∀ i, streetReturnGap (n + 1) d (streetPicks (prefs i))

def circleTuplesAvoid {n s : ℕ} (j : Fin (n + 1))
    (prefs : Fin n → Fin s → Fin (n + 1)) : Prop :=
  ∀ i, let ranks := (circlePicks (prefs i)).map (cutCoordinate (n + 1) j.val)
    (∀ r ∈ ranks, 0 < r) ∧ (∀ pair ∈ parkingAdjacent ranks, pair.1 < pair.2)

def liftParking {n s : ℕ} (j : Fin (n + 1)) (prefs : Fin n → Fin s → Fin n) :
    Fin n → Fin s → Fin (n + 1) :=
  fun i k => ⟨liftCoordinate (n + 1) j.val ((prefs i k).val + 1), Nat.mod_lt _ (by omega)⟩

theorem circlePicks_bound {n s : ℕ} (row : Fin s → Fin (n + 1)) :
    ∀ a ∈ circlePicks row, a < n + 1 := by
  intro a ha
  rw [circlePicks, List.map_ofFn, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact (row i).isLt

theorem circlePicks_nonempty {n s : ℕ} (hs : 0 < s) (row : Fin s → Fin (n + 1)) :
    circlePicks row ≠ [] := by
  simp [circlePicks, List.ofFn_eq_nil_iff, Nat.ne_of_gt hs]

theorem streetPicks_pos {n s : ℕ} (row : Fin s → Fin n) :
    ∀ a ∈ streetPicks row, 0 < a := by
  intro a ha
  rw [streetPicks, List.map_ofFn, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  simp

theorem cutPicks_lift {n s : ℕ} (j : Fin (n + 1)) (prefs : Fin n → Fin s → Fin n)
    (i : Fin n) :
    (circlePicks (liftParking j prefs i)).map (cutCoordinate (n + 1) j.val) =
      streetPicks (prefs i) := by
  simp only [circlePicks, streetPicks, List.map_ofFn]
  congr 1
  funext k
  exact cut_lift_coordinate j.isLt (Nat.succ_lt_succ (prefs i k).isLt)

theorem cutParking_eq_lift {n s : ℕ} (j : Fin (n + 1))
    (prefs : Fin n → Fin s → Fin (n + 1)) (h : circleTuplesAvoid j prefs) :
    ∃ street : Fin n → Fin s → Fin n,
      (∀ i, streetPicks (street i) =
        (circlePicks (prefs i)).map (cutCoordinate (n + 1) j.val)) ∧ liftParking j street = prefs := by
  have hpos (i : Fin n) (k : Fin s) : 0 < cutCoordinate (n + 1) j.val (prefs i k).val := by
    apply (h i).1
    simp only [circlePicks, List.map_ofFn, List.mem_ofFn]
    exact ⟨k, rfl⟩
  let street : Fin n → Fin s → Fin n := fun i k =>
    ⟨cutCoordinate (n + 1) j.val (prefs i k).val - 1, by
      have hlt : cutCoordinate (n + 1) j.val (prefs i k).val < n + 1 :=
        Nat.mod_lt _ (Nat.zero_lt_succ n)
      have := hpos i k
      omega⟩
  have hstreet (i : Fin n) (k : Fin s) :
      (street i k).val + 1 = cutCoordinate (n + 1) j.val (prefs i k).val := by
    have := hpos i k
    dsimp [street]
    omega
  refine ⟨street, ?_, ?_⟩
  · intro i
    simp only [streetPicks, circlePicks, List.map_ofFn]
    congr 1
    funext k
    exact hstreet i k
  · funext i k
    apply Fin.ext
    change liftCoordinate (n + 1) j.val ((street i k).val + 1) = (prefs i k).val
    rw [hstreet, lift_cut_coordinate j.isLt (prefs i k).isLt]

theorem circleRun_cut {n s : ℕ} (hs : 0 < s) (j : Fin (n + 1))
    {circle : Fin n → Fin s → Fin (n + 1)} {street : Fin n → Fin s → Fin n}
    (hranks : ∀ i, (circlePicks (circle i)).map (cutCoordinate (n + 1) j.val) =
      streetPicks (street i))
    (hgood : (none ∉ circleRun circle ∧ some j.val ∉ circleRun circle) ∨
      none ∉ streetRun street) :
    (circleRun circle).map (Option.map (cutCoordinate (n + 1) j.val)) = streetRun street := by
  let rows := List.ofFn (fun i => circlePicks (circle i))
  have hcircle : rows.map (circleAttempts (n + 1)) =
      List.ofFn (fun i => circleAttempts (n + 1) (circlePicks (circle i))) := by
    simp only [rows, List.map_ofFn]
    rfl
  have hstreet :
      rows.map (fun picks => streetAttempts (n + 1) (picks.map (cutCoordinate (n + 1) j.val))) =
      List.ofFn (fun i => streetAttempts (n + 1) (streetPicks (street i))) := by
    simp only [rows, List.map_ofFn]
    congr 1
    funext i
    change streetAttempts _ ((circlePicks (circle i)).map _) = _
    rw [hranks]
  have hrows : ∀ picks ∈ rows, picks ≠ [] ∧
      ∀ a ∈ picks, a < n + 1 ∧ 0 < cutCoordinate (n + 1) j.val a := by
    intro picks hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
    refine ⟨circlePicks_nonempty hs _, fun a ha => ⟨circlePicks_bound _ a ha, ?_⟩⟩
    have hm : cutCoordinate (n + 1) j.val a ∈
        (circlePicks (circle i)).map (cutCoordinate (n + 1) j.val) := List.mem_map_of_mem ha
    rw [hranks] at hm
    exact streetPicks_pos _ _ hm
  have h := parkingRun_cut j.isLt hrows
  rw [hcircle, hstreet] at h
  exact h hgood

theorem circle_cut_success {n s d : ℕ} (hs : 0 < s) (hd : 0 < d) (j : Fin (n + 1))
    (circle : Fin n → Fin s → Fin (n + 1)) :
    (circleConditioned j d circle ∧ circleTuplesAvoid j circle) ↔
      ∃ street, streetSuccess d street ∧ streetFits d street ∧ liftParking j street = circle := by
  constructor
  · rintro ⟨hc, hr⟩
    obtain ⟨street, hcut, hlift⟩ := cutParking_eq_lift j circle hr
    have hrow (i : Fin n) : streetAdmissible d (streetPicks (street i)) ∧
        streetReturnGap (n + 1) d (streetPicks (street i)) := by
      rw [hcut]
      exact (circle_admissible_cut_iff j.isLt (circlePicks_bound _) (fun p hp =>
        Nat.le_of_lt ((hr i).2 p hp))).mp (hc.1 i)
    have ht := circleRun_cut hs j (fun i => (hcut i).symm) (Or.inl hc.2)
    refine ⟨street, ⟨fun i => (hrow i).1, ?_⟩, fun i => (hrow i).2, hlift⟩
    rw [← ht]
    intro hm
    obtain ⟨spot, hmem, he⟩ := List.mem_map.mp hm
    cases spot with
    | none => exact hc.2.1 hmem
    | some a => simp at he
  · rintro ⟨street, hsuc, hfit, rfl⟩
    have hcut := cutPicks_lift j street
    have htr := circleRun_cut hs j hcut (Or.inr hsuc.2)
    have hr (i : Fin n) :
        ∀ p ∈ parkingAdjacent (streetPicks (street i)), p.1 < p.2 :=
      streetAdmissible_ordered hd (hsuc.1 i)
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      apply (circle_admissible_cut_iff j.isLt (circlePicks_bound _) (fun p hp => ?_)).mpr
      · rw [hcut]
        exact ⟨hsuc.1 i, hfit i⟩
      · rw [hcut] at hp
        exact Nat.le_of_lt (hr i p hp)
    · intro hm
      apply hsuc.2
      rw [← htr]
      exact List.mem_map.mpr ⟨none, hm, rfl⟩
    · intro hm
      have hz : cutCoordinate (n + 1) j.val j.val = 0 :=
        (cut_coordinate_zero_iff j.isLt j.isLt).2 rfl
      have hm' : some 0 ∈ streetRun street := by
        rw [← htr]
        exact List.mem_map.mpr ⟨some j.val, hm, by simp [hz]⟩
      rcases parkingFold_mem hm' with hn | ⟨attempts, hmem, ha⟩
      · simp at hn
      · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hmem
        have hne : streetPicks (street i) ≠ [] := by
          simp [streetPicks, List.ofFn_eq_nil_iff, Nat.ne_of_gt hs]
        exact Nat.lt_irrefl _ (streetAttempts_pos hne (streetPicks_pos _) _ ha)
    · intro i
      dsimp only
      rw [hcut]
      exact ⟨streetPicks_pos _, hr i⟩
