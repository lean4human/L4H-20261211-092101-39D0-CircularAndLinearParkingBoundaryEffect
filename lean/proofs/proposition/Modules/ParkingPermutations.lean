import ParkingRowChoice

theorem parkingChoice_free {trace : List (Option ℕ)} {attempts : List ℕ} {a : ℕ}
    (h : parkingChoice trace attempts = some a) :
    some a ∉ trace := by
  have ha := (List.find?_eq_some_iff_append.mp h).1
  simpa using ha

theorem parkingFold_nodup {queues : List (List ℕ)} {trace : List (Option ℕ)}
    (ht : trace.Nodup) (hn : none ∉ queues.foldl parkingStep trace) :
    (queues.foldl parkingStep trace).Nodup := by
  induction queues generalizing trace with
  | nil => exact ht
  | cons row rest ih =>
    apply ih _ hn
    rw [parkingStep, List.nodup_append]
    refine ⟨ht, by simp, ?_⟩
    intro x hx y hy hxy
    have hx' : x = parkingChoice trace row := hxy.trans (List.mem_singleton.mp hy)
    cases he : parkingChoice trace row with
    | none =>
      exact hn ((parkingFold_prefix (queues := rest) (trace := parkingStep trace row)).subset
        (by simp [parkingStep, he]))
    | some a => exact parkingChoice_free he ((hx'.trans he) ▸ hx)

theorem streetPicks_bound {n s : ℕ} (row : Fin s → Fin n) :
    ∀ a ∈ streetPicks row, a < n + 1 := by
  intro a ha
  rw [streetPicks, List.map_ofFn, List.mem_ofFn] at ha
  obtain ⟨i, rfl⟩ := ha
  exact Nat.succ_lt_succ (row i).isLt

theorem streetAttempts_bound {m : ℕ} {picks : List ℕ} (hp : ∀ a ∈ picks, a < m) :
    ∀ a ∈ streetAttempts m picks, a < m := by
  intro a ha
  rcases List.mem_append.mp ha with hm | hm
  · exact hp a hm
  · exact (streetScan_mem.mp hm).2

def streetOrderTrace {n : ℕ} (perm : Equiv.Perm (Fin n)) : List (Option ℕ) :=
  List.ofFn (fun i => some ((perm i).val + 1))

theorem streetOrderTrace_get {n : ℕ} (perm : Equiv.Perm (Fin n)) {i : ℕ}
    (hi : i < (streetOrderTrace perm).length) :
    (streetOrderTrace perm)[i] = some ((perm ⟨i, by
      simpa only [streetOrderTrace, List.length_ofFn] using hi⟩).val + 1) := by
  exact List.getElem_ofFn _

theorem streetRun_order {n s : ℕ} (hs : 0 < s) {prefs : Fin n → Fin s → Fin n}
    (hn : none ∉ streetRun prefs) :
    ∃ perm : Equiv.Perm (Fin n), streetRun prefs = streetOrderTrace perm := by
  have hlen : (streetRun prefs).length = n := by simp [streetRun, parkingRun_length]
  have hindex (i : Fin n) : i.val < (streetRun prefs).length := by rw [hlen]; exact i.isLt
  have hvalid (i : Fin n) : ∃ a : Fin n, (streetRun prefs)[i.val]'(hindex i) = some (a.val + 1) := by
    have hm := List.getElem_mem (hindex i)
    cases he : (streetRun prefs)[i.val]'(hindex i) with
    | none => exact (hn (he ▸ hm)).elim
    | some a =>
      rcases parkingFold_mem (he ▸ hm) with hempty | ⟨attempts, hmem, ha⟩
      · simp at hempty
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hmem
        have hlt := streetAttempts_bound (streetPicks_bound (prefs k)) a ha
        have hne : streetPicks (prefs k) ≠ [] := by
          simp [streetPicks, List.ofFn_eq_nil_iff, Nat.ne_of_gt hs]
        have hp := streetAttempts_pos hne (streetPicks_pos _) a ha
        exact ⟨⟨a - 1, by omega⟩, congrArg some (show a = (a - 1) + 1 by omega)⟩
  classical
  choose rank hr using hvalid
  have hnodup : (streetRun prefs).Nodup := parkingFold_nodup (by simp) hn
  have hinj : Function.Injective rank := by
    intro a b he
    apply Fin.ext
    apply hnodup.getElem_inj.mp
    rw [hr, hr, he]
  let perm : Equiv.Perm (Fin n) :=
    Equiv.ofBijective rank ((Nat.bijective_iff_injective_and_card _).mpr ⟨hinj, rfl⟩)
  refine ⟨perm, ?_⟩
  apply List.ext_getElem (by simp [hlen, streetOrderTrace])
  intro i hi hright
  rw [streetOrderTrace_get]
  exact hr ⟨i, by omega⟩

def streetLandsAt {n s : ℕ} (perm : Equiv.Perm (Fin n)) (i : Fin n)
    (row : Fin s → Fin n) : Prop :=
  let picks := streetPicks row
  let spot := (perm i).val + 1
  let occupied : ℕ → Prop := fun p =>
    ∃ k : Fin n, k.val < i.val ∧ p = (perm k).val + 1
  (spot ∈ picks ∧ ∀ p ∈ picks, p < spot → occupied p) ∨
  ((∀ p ∈ picks, occupied p) ∧ parkingLast picks ≤ spot ∧
    ∀ p, parkingLast picks ≤ p → p < spot → occupied p)

theorem streetOrderTrace_occupied {n : ℕ} (perm : Equiv.Perm (Fin n)) (i : Fin n) (p : ℕ) :
    some p ∈ (streetOrderTrace perm).take i.val ↔
      ∃ k : Fin n, k.val < i.val ∧ p = (perm k).val + 1 := by
  simp only [List.mem_take_iff_getElem, streetOrderTrace, List.length_ofFn, List.getElem_ofFn]
  constructor
  · rintro ⟨k, hk, he⟩
    exact ⟨⟨k, by omega⟩, by change k < i.val; omega, (Option.some.inj he).symm⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k.val, by omega, rfl⟩

theorem streetOrderTrace_fresh {n : ℕ} (perm : Equiv.Perm (Fin n)) (i : Fin n) :
    some ((perm i).val + 1) ∉ (streetOrderTrace perm).take i.val := by
  intro hm
  obtain ⟨k, hk, he⟩ := (streetOrderTrace_occupied perm i _).mp hm
  have hi : i = k := perm.injective (Fin.ext (by omega))
  exact Nat.lt_irrefl _ (hi ▸ hk)

theorem streetLandsAt_iff_choice {n s d : ℕ} (hd : 0 < d)
    (perm : Equiv.Perm (Fin n)) (i : Fin n) (row : Fin s → Fin n)
    (h : streetAdmissible d (streetPicks row)) :
    streetLandsAt perm i row ↔
      parkingChoice ((streetOrderTrace perm).take i.val) (streetAttempts (n + 1) (streetPicks row)) =
        some ((perm i).val + 1) := by
  rw [streetChoice_iff (parkingPairwise_of_adjacent (streetAdmissible_ordered hd h))
    (streetOrderTrace_fresh perm i) (Nat.succ_lt_succ (perm i).isLt)]
  simp only [streetLandsAt, streetOrderTrace_occupied]

theorem streetRun_choice_at {n s : ℕ} (prefs : Fin n → Fin s → Fin n) (i : Fin n) :
    ((streetRun prefs)[i.val]?).getD none =
      parkingChoice ((streetRun prefs).take i.val) (streetAttempts (n + 1) (streetPicks (prefs i))) := by
  let queues := List.ofFn (fun k => streetAttempts (n + 1) (streetPicks (prefs k)))
  have hi : i.val < queues.length := by simp [queues]
  have h := parkingRun_choice_at hi
  have he : queues[i.val] = streetAttempts (n + 1) (streetPicks (prefs i)) := by
    simp [queues, List.getElem_ofFn]
  rw [he] at h
  exact h

theorem streetRun_eq_order_iff {n s d : ℕ} (hd : 0 < d)
    (perm : Equiv.Perm (Fin n)) (prefs : Fin n → Fin s → Fin n)
    (ha : ∀ i, streetAdmissible d (streetPicks (prefs i))) :
    streetRun prefs = streetOrderTrace perm ↔ ∀ i, streetLandsAt perm i (prefs i) := by
  have hlen : (streetRun prefs).length = n := by simp [streetRun, parkingRun_length]
  have horderlen : (streetOrderTrace perm).length = n := by simp [streetOrderTrace]
  have hindex (i : Fin n) : i.val < (streetRun prefs).length := by rw [hlen]; exact i.isLt
  have hchoice (i : Fin n) : (streetRun prefs)[i.val]'(hindex i) =
      parkingChoice ((streetRun prefs).take i.val) (streetAttempts (n + 1) (streetPicks (prefs i))) := by
    simpa only [List.getElem?_eq_getElem (hindex i), Option.getD_some] using streetRun_choice_at prefs i
  constructor
  · intro h i
    apply (streetLandsAt_iff_choice hd perm i _ (ha i)).2
    have he := streetRun_choice_at prefs i
    rw [h] at he
    rw [← he, List.getElem?_eq_getElem (by rw [horderlen]; exact i.isLt)]
    simp [streetOrderTrace, List.getElem_ofFn]
  · intro h
    suffices hall : ∀ (i : ℕ) (hi : i < n),
        (streetRun prefs)[i]'(by omega) = some ((perm ⟨i, hi⟩).val + 1) by
      apply List.ext_getElem (hlen.trans horderlen.symm)
      intro i hi hi'
      rw [streetOrderTrace_get]
      exact hall i (by omega)
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      let ind : Fin n := ⟨i, hi⟩
      have hpref : (streetRun prefs).take i = (streetOrderTrace perm).take i := by
        apply List.ext_getElem (by simp [hlen, horderlen])
        intro k hk hk'
        have hki : k < i := by simp only [List.length_take] at hk; omega
        rw [List.getElem_take, List.getElem_take, streetOrderTrace_get]
        exact ih k hki (by omega)
      change (streetRun prefs)[ind.val]'(hindex ind) = some ((perm ind).val + 1)
      rw [hchoice]
      change parkingChoice ((streetRun prefs).take i) _ = _
      rw [hpref]
      exact (streetLandsAt_iff_choice hd perm ind _ (ha ind)).1 (h ind)
