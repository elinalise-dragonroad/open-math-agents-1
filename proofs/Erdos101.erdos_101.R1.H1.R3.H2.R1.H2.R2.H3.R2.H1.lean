import OMAReductions.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2

-- Step Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R2.H3.R2.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R2.H3.R2
-- Credit: @elinalise-dragonroad
-- H1 := ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 → (W1 ∪ W2 ∪ W3).card = W1.card + W2.card + W3.card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R3_H2_R1_H2_R2_H3_R2.H1 := by
  intro W1 W2 W3 h12 h13 h23
  have he3 : W1 ∩ W3 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h13
  have he23 : W2 ∩ W3 = ∅ := Finset.disjoint_iff_inter_eq_empty.mp h23
  have hu : Disjoint (W1 ∪ W2) W3 := by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.union_inter_distrib_right, he3, he23,
      Finset.union_empty]
  rw [Finset.card_union_of_disjoint hu, Finset.card_union_of_disjoint h12]

