import ParkingCircularRows

def smallStreetSuccess (prefs : Fin 3 → Fin 2 → Fin 3) : Prop :=
  (∀ i : Fin 3, (prefs i 0).val < (prefs i 1).val) ∧ none ∉ streetRun prefs

instance smallStreetSuccessDecidable (prefs : Fin 3 → Fin 2 → Fin 3) :
    Decidable (smallStreetSuccess prefs) := by
  unfold smallStreetSuccess
  infer_instance

theorem smallStreetSuccess_iff (prefs : Fin 3 → Fin 2 → Fin 3) :
    smallStreetSuccess prefs ↔ streetSuccess 1 prefs := by
  have hp (i : Fin 3) :
      streetPicks (prefs i) = [(prefs i 0).val + 1, (prefs i 1).val + 1] := by
    rfl
  simp only [smallStreetSuccess, streetSuccess, streetAdmissible, hp]
  have h (i : Fin 3) :
      (∀ p ∈ parkingAdjacent [(prefs i 0).val + 1, (prefs i 1).val + 1], p.1 + 1 ≤ p.2) ↔
        (prefs i 0).val < (prefs i 1).val := by
    change (∀ p ∈ [((prefs i 0).val + 1, (prefs i 1).val + 1)], p.1 + 1 ≤ p.2) ↔ _
    simp only [List.mem_singleton, forall_eq]
    omega
  simp only [h]

theorem smallStreetFits (prefs : Fin 3 → Fin 2 → Fin 3) : streetFits 1 prefs := by
  intro i
  change (prefs i 1).val + 1 + 1 ≤ (prefs i 0).val + 1 + (3 + 1)
  have h := (prefs i 1).isLt
  omega

def smallStreetRow (a : Fin 3) : Fin 2 → Fin 3 :=
  ![![0, 1], ![0, 2], ![1, 2]] a

theorem smallStreetRow_valid (a : Fin 3) : (smallStreetRow a 0).val < (smallStreetRow a 1).val := by
  fin_cases a <;> decide

theorem smallStreetRow_bijective :
    Function.Bijective (fun a : Fin 3 =>
      (⟨smallStreetRow a, smallStreetRow_valid a⟩ : {row : Fin 2 → Fin 3 // (row 0).val < (row 1).val})) := by
  constructor
  · intro a b he
    have h : smallStreetRow a = smallStreetRow b := congrArg Subtype.val he
    clear he
    fin_cases a <;> fin_cases b <;> first | rfl | exact (by
      have h' : False := by simp [smallStreetRow, funext_iff, Fin.forall_fin_two] at h
      exact h'.elim)
  · intro row
    have he : ![row.val 0, row.val 1] = row.val := by
      funext i
      fin_cases i <;> rfl
    have hp := row.2
    generalize ha : row.val 0 = a at he hp
    generalize hb : row.val 1 = b at he hp
    fin_cases a <;> fin_cases b <;> first
      | exact ⟨0, Subtype.ext he⟩
      | exact ⟨1, Subtype.ext he⟩
      | exact ⟨2, Subtype.ext he⟩
      | exact ((by decide : ¬ _) hp).elim

def smallStreetCandidates (a : Fin 3) : Fin 3 × Fin 3 → (Fin 3 → Fin 2 → Fin 3) :=
  fun bc => ![smallStreetRow a, smallStreetRow bc.1, smallStreetRow bc.2]

def smallStreetCandidateOK (a : Fin 3) (bc : Fin 3 × Fin 3) : Prop :=
  none ∉ streetRun (smallStreetCandidates a bc)

instance (a : Fin 3) (bc : Fin 3 × Fin 3) : Decidable (smallStreetCandidateOK a bc) := by
  unfold smallStreetCandidateOK
  infer_instance

theorem smallStreet_candidates_count :
    (∑ a : Fin 3, (Finset.univ.filter (smallStreetCandidateOK a)).card) = 24 := by
  rw [Fin.sum_univ_three]
  have h0 : (Finset.univ.filter (smallStreetCandidateOK 0)).card = 8 := by decide
  have h1 : (Finset.univ.filter (smallStreetCandidateOK 1)).card = 8 := by decide
  have h2 : (Finset.univ.filter (smallStreetCandidateOK 2)).card = 8 := by decide
  rw [h0, h1, h2]

theorem smallStreet_count :
    Nat.card {prefs : Fin 3 → Fin 2 → Fin 3 // streetSuccess 1 prefs} = 24 := by
  let f : (Σ a : Fin 3, {bc : Fin 3 × Fin 3 // smallStreetCandidateOK a bc}) →
      {prefs : Fin 3 → Fin 2 → Fin 3 // streetSuccess 1 prefs} := fun x =>
    ⟨smallStreetCandidates x.1 x.2.val, (smallStreetSuccess_iff _).mp ⟨by
      intro i
      fin_cases i
      · exact smallStreetRow_valid x.1
      · exact smallStreetRow_valid x.2.val.1
      · exact smallStreetRow_valid x.2.val.2
    , x.2.2⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨a, ⟨⟨b,c⟩, hb⟩⟩ ⟨a', ⟨⟨b',c'⟩, hb'⟩⟩ he
      have h (i : Fin 3) := congrFun (congrArg Subtype.val he) i
      have ha : a = a' := smallStreetRow_bijective.1 (Subtype.ext (h 0))
      have hbb : b = b' := smallStreetRow_bijective.1 (Subtype.ext (h 1))
      have hc : c = c' := smallStreetRow_bijective.1 (Subtype.ext (h 2))
      subst a' b' c'
      rfl
    · intro x
      obtain ⟨a, ha⟩ := smallStreetRow_bijective.2 ⟨x.val 0, ((smallStreetSuccess_iff _).2 x.2).1 0⟩
      obtain ⟨b, hb⟩ := smallStreetRow_bijective.2 ⟨x.val 1, ((smallStreetSuccess_iff _).2 x.2).1 1⟩
      obtain ⟨c, hc⟩ := smallStreetRow_bijective.2 ⟨x.val 2, ((smallStreetSuccess_iff _).2 x.2).1 2⟩
      have he : smallStreetCandidates a (b,c) = x.val := by
        funext i
        fin_cases i
        · exact congrArg Subtype.val ha
        · exact congrArg Subtype.val hb
        · exact congrArg Subtype.val hc
      exact ⟨⟨a, ⟨(b,c), by unfold smallStreetCandidateOK; rw [he]; exact x.2.2⟩⟩, Subtype.ext he⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sigma]
  simp_rw [Nat.card_eq_fintype_card, ← Finset.card_univ (α := {bc : Fin 3 × Fin 3 // smallStreetCandidateOK _ bc})]
  change (∑ a : Fin 3, (Finset.univ.filter (smallStreetCandidateOK a)).card) = 24
  exact smallStreet_candidates_count

theorem smallCircleCut_count (j : Fin 4) :
    Nat.card {prefs : Fin 3 → Fin 2 → Fin 4 // circleAvoidsCut j 1 prefs} = 24 := by
  rw [circleAvoidsCut_card (by decide) (by decide), ← streetFamily_card (by decide) (by decide)]
  have he (prefs : Fin 3 → Fin 2 → Fin 3) : streetSuccess 1 prefs ∧ streetFits 1 prefs ↔
      streetSuccess 1 prefs := ⟨And.left, fun h => ⟨h, smallStreetFits prefs⟩⟩
  change Nat.card {prefs : Fin 3 → Fin 2 → Fin 3 // streetSuccess 1 prefs ∧ streetFits 1 prefs} = 24
  rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
  exact smallStreet_count
