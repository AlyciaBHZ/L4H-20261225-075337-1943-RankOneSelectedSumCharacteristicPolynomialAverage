import Target
import SelectedAverage

theorem wishpool_solution : wishpool_target_prop := by
  intro k n _ hn P hp r
  rw [RankUpdate.average k n (by omega) P hp.1.2 r,smul_smul,one_div,
    inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast (show n ≠ 0 by omega))),one_smul]
