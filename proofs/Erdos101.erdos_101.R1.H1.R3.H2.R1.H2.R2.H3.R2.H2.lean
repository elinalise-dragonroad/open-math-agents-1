import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R2.H3.R2.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R2.H3.R2
-- Credit: @elinalise-dragonroad
-- H2 := ∀ S X Y Z : Finset ℝ², X ⊆ S → Y ⊆ S → Z ⊆ S → X.card ≤ S.card ∧ Y.card ≤ S.card ∧ Z.card ≤ S.card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2.H2 := by
  intro S X Y Z hX hY hZ
  exact ⟨Finset.card_le_card hX, Finset.card_le_card hY, Finset.card_le_card hZ⟩

