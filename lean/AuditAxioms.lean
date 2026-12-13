import MatroidSSWorldRecords

-- Core soundness engine theorems (6)
#print axioms MatroidSS.eval_of_isAllZero
#print axioms MatroidSS.wf_add
#print axioms MatroidSS.eval_add
#print axioms MatroidSS.two_copy_ci_swap_invariant
#print axioms MatroidSS.eval_of_checkWit
#print axioms MatroidSS.verifyDualCert_sound

-- Port A exported theorems (4)
#print axioms MatroidSS.PortA.certA_valid
#print axioms MatroidSS.PortA.matroid_A_world_record
#print axioms MatroidSS.PortA.matroid_A_beats_standing
#print axioms MatroidSS.PortA.matroid_A_superadditive

-- Port F exported theorems (4)
#print axioms MatroidSS.PortF.certF_valid
#print axioms MatroidSS.PortF.matroid_F_world_record
#print axioms MatroidSS.PortF.matroid_F_beats_standing
#print axioms MatroidSS.PortF.matroid_F_superadditive

-- Port Q exported theorems (4)
#print axioms MatroidSS.PortQ.certQ_valid
#print axioms MatroidSS.PortQ.matroid_Q_world_record
#print axioms MatroidSS.PortQ.matroid_Q_beats_standing
#print axioms MatroidSS.PortQ.matroid_Q_superadditive

-- Master & symmetry-group validity theorems (4)
#print axioms MatroidSS.groups_A_valid
#print axioms MatroidSS.groups_F_valid
#print axioms MatroidSS.groups_Q_valid
#print axioms MatroidSS.all_three_world_records
