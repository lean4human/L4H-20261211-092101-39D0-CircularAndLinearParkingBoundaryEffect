import ParkingPermutations

def streetFamily {n s : ℕ} (d : ℕ) (filter : (Fin s → Fin n) → Prop) :=
  {prefs : Fin n → Fin s → Fin n // streetSuccess d prefs ∧ ∀ i, filter (prefs i)}

def streetFibre {n s : ℕ} (d : ℕ) (filter : (Fin s → Fin n) → Prop)
    (perm : Equiv.Perm (Fin n)) (i : Fin n) :=
  {row : Fin s → Fin n // streetAdmissible d (streetPicks row) ∧ filter row ∧ streetLandsAt perm i row}

noncomputable def streetPermutationCount {n s : ℕ} (d : ℕ) (filter : (Fin s → Fin n) → Prop) : ℕ :=
  ∑ perm : Equiv.Perm (Fin n), ∏ i : Fin n, Nat.card (streetFibre d filter perm i)

theorem streetOrderTrace_injective {n : ℕ} :
    Function.Injective (streetOrderTrace (n := n)) := by
  intro a b he
  apply Equiv.ext
  intro i
  apply Fin.ext
  have hx := congrArg (fun ls : List (Option ℕ) => ls[i.val]?) he
  have ha : i.val < (streetOrderTrace a).length := by simp [streetOrderTrace]
  have hb : i.val < (streetOrderTrace b).length := by simp [streetOrderTrace]
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb,
    streetOrderTrace_get, streetOrderTrace_get] at hx
  exact Nat.succ.inj (Option.some.inj (Option.some.inj hx))

def streetOrderForget {n s d : ℕ} (hd : 0 < d) (filter : (Fin s → Fin n) → Prop)
    (x : Σ perm : Equiv.Perm (Fin n), ∀ i : Fin n, streetFibre d filter perm i) :
    streetFamily d filter := by
  let prefs := fun i => (x.2 i).val
  have had : ∀ i, streetAdmissible d (streetPicks (prefs i)) := fun i => (x.2 i).2.1
  refine ⟨prefs, ⟨had, ?_⟩, fun i => (x.2 i).2.2.1⟩
  rw [(streetRun_eq_order_iff hd x.1 prefs had).2 (fun i => (x.2 i).2.2.2)]
  simp [streetOrderTrace, List.mem_ofFn]

theorem streetOrderForget_trace {n s d : ℕ} (hd : 0 < d) (filter : (Fin s → Fin n) → Prop)
    (x : Σ perm : Equiv.Perm (Fin n), ∀ i : Fin n, streetFibre d filter perm i) :
    streetRun (streetOrderForget hd filter x).val = streetOrderTrace x.1 := by
  apply (streetRun_eq_order_iff hd x.1 _ (fun i => (x.2 i).2.1)).2
  exact fun i => (x.2 i).2.2.2

theorem streetFamily_card {n s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (filter : (Fin s → Fin n) → Prop) :
    Nat.card (streetFamily d filter) = streetPermutationCount d filter := by
  classical
  have hb : Function.Bijective (streetOrderForget hd filter) := by
    constructor
    · rintro ⟨p, rows⟩ ⟨q, other⟩ he
      have hpq : p = q := by
        apply streetOrderTrace_injective
        rw [← streetOrderForget_trace hd filter ⟨p, rows⟩,
          ← streetOrderForget_trace hd filter ⟨q, other⟩, he]
      subst q
      congr 1
      funext i
      apply Subtype.ext
      exact congrFun (congrArg Subtype.val he) i
    · intro x
      obtain ⟨perm, hperm⟩ := streetRun_order hs x.2.1.2
      have hrow := (streetRun_eq_order_iff hd perm x.val x.2.1.1).1 hperm
      refine ⟨⟨perm, fun i => ⟨x.val i, x.2.1.1 i, x.2.2 i, hrow i⟩⟩, ?_⟩
      exact Subtype.ext rfl
  have hcard := Nat.card_congr (Equiv.ofBijective (streetOrderForget hd filter) hb).symm
  let fibreFinite (perm : Equiv.Perm (Fin n)) (i : Fin n) :
      Finite (streetFibre d filter perm i) := by
    unfold streetFibre
    infer_instance
  let fibresFinite (perm : Equiv.Perm (Fin n)) :
      Finite ((i : Fin n) → streetFibre d filter perm i) := inferInstance
  rw [Nat.card_sigma] at hcard
  simp_rw [Nat.card_pi] at hcard
  exact hcard

def circleAvoidsCut {n s : ℕ} (j : Fin (n + 1)) (d : ℕ)
    (prefs : Fin n → Fin s → Fin (n + 1)) : Prop :=
  circleConditioned j d prefs ∧ circleTuplesAvoid j prefs ∧ circleSweepsAvoid j prefs

theorem circleAvoidsCut_iff {n s d : ℕ} (hs : 0 < s) (j : Fin (n + 1))
    (prefs : Fin n → Fin s → Fin (n + 1)) :
    circleAvoidsCut j d prefs ↔ circleConditioned j d prefs ∧ circleTuplesAvoid j prefs :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, circle_sweeps_of_tuples hs j h.1 h.2⟩⟩

theorem circleAvoidsCut_iff_lift {n s d : ℕ} (hs : 0 < s) (hd : 0 < d)
    (j : Fin (n + 1)) (prefs : Fin n → Fin s → Fin (n + 1)) :
    circleAvoidsCut j d prefs ↔
      ∃ street, streetSuccess d street ∧ streetFits d street ∧ liftParking j street = prefs :=
  (circleAvoidsCut_iff hs j prefs).trans (circle_cut_success hs hd j prefs)

theorem circleAvoidsCut_card {n s d : ℕ} (hs : 0 < s) (hd : 0 < d) (j : Fin (n + 1)) :
    Nat.card {prefs : Fin n → Fin s → Fin (n + 1) // circleAvoidsCut j d prefs} =
      streetPermutationCount d (fun row : Fin s → Fin n => streetReturnGap (n + 1) d (streetPicks row)) := by
  let lift : streetFamily d (fun row : Fin s → Fin n => streetReturnGap (n + 1) d (streetPicks row)) →
      {prefs : Fin n → Fin s → Fin (n + 1) // circleAvoidsCut j d prefs} :=
    fun x => ⟨liftParking j x.val, (circleAvoidsCut_iff_lift hs hd j _).2 ⟨x.val, x.2.1, x.2.2, rfl⟩⟩
  have hb : Function.Bijective lift := by
    constructor
    · intro a b he
      apply Subtype.ext
      exact lift_preferences_injective j (congrArg Subtype.val he)
    · intro x
      obtain ⟨street, hp, hr, he⟩ := (circleAvoidsCut_iff_lift hs hd j x.val).1 x.2
      exact ⟨⟨street, hp, hr⟩, Subtype.ext he⟩
  rw [← Nat.card_congr (Equiv.ofBijective lift hb)]
  exact streetFamily_card hs hd (fun row : Fin s → Fin n => streetReturnGap (n + 1) d (streetPicks row))

theorem plainStreet_card {n s d : ℕ} (hs : 0 < s) (hd : 0 < d) :
    Nat.card {prefs : Fin n → Fin s → Fin n // streetSuccess d prefs} =
      streetPermutationCount d (fun _ : Fin s → Fin n => True) := by
  have he (prefs : Fin n → Fin s → Fin n) : streetSuccess d prefs ↔
      streetSuccess d prefs ∧ ∀ _ : Fin n, True :=
    ⟨fun h => ⟨h, fun _ => trivial⟩, And.left⟩
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact streetFamily_card hs hd (fun _ : Fin s → Fin n => True)
