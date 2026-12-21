import Target
import ParkingExample

theorem wishpool_solution : wishpool_target_prop := by
  intro n s d hn hs hd j
  change
    (∀ prefs, circleAvoidsCut j d prefs ↔ circleConditioned j d prefs ∧ circleTuplesAvoid j prefs) ∧
    Function.Injective (liftParking (s := s) j) ∧
    (∀ prefs, circleAvoidsCut j d prefs ↔
      ∃ street, streetSuccess d street ∧ streetFits d street ∧ liftParking j street = prefs) ∧
    (∀ street, streetSuccess d street → streetFits d street →
      (circleRun (liftParking j street)).map (Option.map (cutCoordinate (n + 1) j.val)) =
        streetRun street) ∧
    Nat.card (circleVacancyFamily s d j) = circularParkingFormula n s d ∧
    Nat.card {prefs : Fin n → Fin s → Fin (n + 1) // circleAvoidsCut j d prefs} =
      streetPermutationCount d (fun row : Fin s → Fin n => streetReturnGap (n + 1) d (streetPicks row)) ∧
    Nat.card {prefs : Fin n → Fin s → Fin n // streetSuccess d prefs} =
      streetPermutationCount d (fun _ : Fin s → Fin n => True) ∧ _ ∧ _ ∧ _
  have hc := circleVacancyFamily_card hn hs hd j
  have hb := circleAvoidsCut_card hs hd j
  have hl := plainStreet_card (n := n) hs hd
  refine ⟨circleAvoidsCut_iff hs j, lift_preferences_injective j, circleAvoidsCut_iff_lift hs hd j,
    ?_, hc, hb, hl, ?_, ?_, ?_⟩
  · intro street hsuccess _
    exact circleRun_cut hs j (cutPicks_lift j street) (Or.inr hsuccess.2)
  · change (Nat.card (circleVacancyFamily s d j) : ℤ) -
      (Nat.card {prefs : Fin n → Fin s → Fin (n + 1) // circleAvoidsCut j d prefs} : ℤ) = _
    rw [hc, hb]
    rfl
  · change (Nat.card (circleVacancyFamily s d j) : ℤ) -
      (Nat.card {prefs : Fin n → Fin s → Fin n // streetSuccess d prefs} : ℤ) = _
    rw [hc, hl]
    rfl
  · intro en es ed
    subst n s d
    change Nat.card (circleVacancyFamily 2 1 j) = 432 ∧
      Nat.card {prefs : Fin 3 → Fin 2 → Fin 4 // circleAvoidsCut j 1 prefs} = 24 ∧
      Nat.card {prefs : Fin 3 → Fin 2 → Fin 3 // streetSuccess 1 prefs} = 24
    exact ⟨hc.trans (by decide), smallCircleCut_count j, smallStreet_count⟩
