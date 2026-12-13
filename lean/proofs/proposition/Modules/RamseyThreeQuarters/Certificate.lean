import RamseyThreeQuarters.Cover

private theorem cover_01 : CircleCovered (0) (37 / 9) :=
  circleCovered_of_chain _ _ [(6, 6), (14, 32), (11, 20), (15, 37), (12, 24), (10, 17), (9, 14), (1, 1), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_02 : CircleCovered (37 / 9) (25 / 3) :=
  circleCovered_of_chain _ _ [(11, 20), (13, 28), (12, 24), (4, 3), (3, 2), (9, 14), (17, 48), (14, 33), (5, 5), (6, 7), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_03 : CircleCovered (25 / 3) (37 / 3) :=
  circleCovered_of_chain _ _ [(4, 3), (2, 1), (14, 33), (16, 43), (15, 38), (7, 9), (6, 7), (12, 25), (20, 67), (17, 49), (8, 12), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_04 : CircleCovered (37 / 3) (35 / 2) :=
  circleCovered_of_chain _ _ [(2, 1), (3, 2), (7, 9), (5, 5), (17, 49), (19, 61), (18, 55), (14, 34), (8, 12), (9, 15), (4, 4), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_05 : CircleCovered (35 / 2) (21) :=
  circleCovered_of_chain _ _ [(2, 1), (5, 5), (6, 7), (8, 12), (9, 15), (1, 1), (4, 4), (11, 22), (12, 26), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_06 : CircleCovered (21) (25) :=
  circleCovered_of_chain _ _ [(5, 5), (8, 12), (9, 15), (11, 22), (12, 26), (4, 4), (7, 10), (14, 35), (15, 40), (2, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_07 : CircleCovered (25) (29) :=
  circleCovered_of_chain _ _ [(8, 12), (11, 22), (12, 26), (14, 35), (15, 40), (7, 10), (10, 19), (17, 51), (18, 57), (5, 6), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_08 : CircleCovered (29) (97 / 3) :=
  circleCovered_of_chain _ _ [(14, 35), (15, 40), (17, 51), (18, 57), (10, 19), (13, 31), (8, 13), (2, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_09 : CircleCovered (97 / 3) (33) :=
  circleCovered_of_chain _ _ [(18, 57), (7, 10), (4, 4), (1, 1), (3, 3), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_10 : CircleCovered (33) (393 / 11) :=
  circleCovered_of_chain _ _ [(18, 57), (20, 70), (10, 19), (13, 31), (16, 46), (8, 13), (1, 1), (3, 3), (2, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_11 : CircleCovered (393 / 11) (37) :=
  circleCovered_of_chain _ _ [(7, 10), (4, 4), (8, 13), (1, 1), (3, 3), (2, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_12 : CircleCovered (37) (81 / 2) :=
  circleCovered_of_chain _ _ [(7, 10), (19, 64), (14, 36), (4, 4), (6, 8), (1, 1), (3, 3), (2, 2), (10, 20), (7, 11), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_13 : CircleCovered (81 / 2) (391 / 9) :=
  circleCovered_of_chain _ _ [(4, 4), (6, 8), (5, 6), (1, 1), (2, 2), (7, 11), (9, 17), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_14 : CircleCovered (391 / 9) (427 / 9) :=
  circleCovered_of_chain _ _ [(4, 4), (5, 6), (10, 20), (14, 37), (11, 24), (9, 17), (8, 14), (4, 5), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_15 : CircleCovered (427 / 9) (463 / 9) :=
  circleCovered_of_chain _ _ [(10, 20), (12, 28), (11, 24), (7, 11), (8, 14), (13, 33), (17, 54), (14, 38), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_16 : CircleCovered (463 / 9) (499 / 9) :=
  circleCovered_of_chain _ _ [(11, 24), (16, 48), (20, 73), (17, 54), (15, 43), (14, 38), (10, 21), (4, 5), (5, 7), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_17 : CircleCovered (499 / 9) (119 / 2) :=
  circleCovered_of_chain _ _ [(7, 11), (8, 14), (3, 3), (1, 1), (6, 9), (16, 49), (18, 61), (17, 55), (13, 34), (7, 12), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_18 : CircleCovered (119 / 2) (63) :=
  circleCovered_of_chain _ _ [(3, 3), (10, 21), (11, 25), (6, 9), (4, 5), (5, 7), (7, 12), (8, 15), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_19 : CircleCovered (63) (67) :=
  circleCovered_of_chain _ _ [(3, 3), (6, 9), (13, 34), (14, 39), (9, 18), (7, 12), (8, 15), (10, 22), (11, 26), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_20 : CircleCovered (67) (71) :=
  circleCovered_of_chain _ _ [(6, 9), (9, 18), (16, 50), (17, 56), (12, 30), (10, 22), (11, 26), (13, 35), (14, 40), (3, 4), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_21 : CircleCovered (71) (75) :=
  circleCovered_of_chain _ _ [(12, 30), (19, 69), (20, 76), (15, 45), (13, 35), (14, 40), (16, 51), (17, 57), (6, 10), (3, 4), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_22 : CircleCovered (75) (157 / 2) :=
  circleCovered_of_chain _ _ [(2, 2), (16, 51), (17, 57), (19, 70), (20, 77), (12, 31), (15, 46), (10, 23), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_23 : CircleCovered (157 / 2) (79) :=
  circleCovered_of_chain _ _ [(2, 2), (20, 77), (9, 19), (6, 10), (3, 4), (5, 8), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_24 : CircleCovered (79) (165 / 2) :=
  circleCovered_of_chain _ _ [(2, 2), (1, 1), (9, 19), (6, 10), (18, 64), (13, 36), (3, 4), (5, 8), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_25 : CircleCovered (165 / 2) (769 / 9) :=
  circleCovered_of_chain _ _ [(1, 1), (6, 10), (8, 16), (3, 4), (5, 8), (4, 6), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_26 : CircleCovered (769 / 9) (805 / 9) :=
  circleCovered_of_chain _ _ [(1, 1), (6, 10), (8, 16), (7, 13), (3, 4), (4, 6), (9, 20), (13, 37), (10, 24), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_27 : CircleCovered (805 / 9) (187 / 2) :=
  circleCovered_of_chain _ _ [(1, 1), (7, 13), (12, 32), (16, 53), (13, 37), (11, 28), (10, 24), (6, 11), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_28 : CircleCovered (187 / 2) (877 / 9) :=
  circleCovered_of_chain _ _ [(1, 1), (14, 42), (13, 37), (9, 20), (10, 24), (15, 48), (19, 73), (16, 54), (2, 3), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_29 : CircleCovered (877 / 9) (203 / 2) :=
  circleCovered_of_chain _ _ [(5, 8), (15, 48), (17, 60), (16, 54), (12, 33), (6, 11), (7, 14), (2, 3), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_30 : CircleCovered (203 / 2) (211 / 2) :=
  circleCovered_of_chain _ _ [(3, 4), (8, 17), (18, 67), (20, 81), (19, 74), (15, 49), (9, 21), (10, 25), (5, 9), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_31 : CircleCovered (211 / 2) (109) :=
  circleCovered_of_chain _ _ [(3, 4), (6, 11), (7, 14), (9, 21), (10, 25), (2, 3), (5, 9), (12, 34), (13, 39), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_32 : CircleCovered (109) (113) :=
  circleCovered_of_chain _ _ [(6, 11), (9, 21), (10, 25), (12, 34), (13, 39), (5, 9), (8, 18), (15, 50), (16, 56), (3, 5), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_33 : CircleCovered (113) (117) :=
  circleCovered_of_chain _ _ [(9, 21), (12, 34), (13, 39), (15, 50), (16, 56), (8, 18), (11, 30), (18, 69), (19, 76), (6, 12), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_34 : CircleCovered (117) (361 / 3) :=
  circleCovered_of_chain _ _ [(15, 50), (16, 56), (18, 69), (19, 76), (11, 30), (14, 45), (9, 22), (3, 5), (1, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_35 : CircleCovered (361 / 3) (121) :=
  circleCovered_of_chain _ _ [(19, 76), (8, 18), (5, 9), (2, 3), (4, 7), (1, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_36 : CircleCovered (121) (249 / 2) :=
  circleCovered_of_chain _ _ [(8, 18), (5, 9), (17, 63), (12, 35), (2, 3), (4, 7), (3, 5), (1, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_37 : CircleCovered (249 / 2) (125) :=
  circleCovered_of_chain _ _ [(5, 9), (7, 15), (4, 7), (3, 5), (1, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

private theorem cover_38 : CircleCovered (125) (130) :=
  circleCovered_of_chain _ _ [(5, 9), (7, 15), (6, 12), (2, 3), (4, 7), (3, 5), (11, 31), (8, 19), (1, 2), (0, 1)]
    (by norm_num [chainValid, liftAt]) (by norm_num [chainValid, liftAt])

theorem cover_130 : CircleCovered 0 130 :=
  circleCovered_join (circleCovered_join (circleCovered_join (circleCovered_join (circleCovered_join cover_01 cover_02) (circleCovered_join cover_03 cover_04)) (circleCovered_join (circleCovered_join cover_05 cover_06) (circleCovered_join cover_07 (circleCovered_join cover_08 cover_09)))) (circleCovered_join (circleCovered_join (circleCovered_join cover_10 cover_11) (circleCovered_join cover_12 (circleCovered_join cover_13 cover_14))) (circleCovered_join (circleCovered_join cover_15 cover_16) (circleCovered_join cover_17 (circleCovered_join cover_18 cover_19))))) (circleCovered_join (circleCovered_join (circleCovered_join (circleCovered_join cover_20 cover_21) (circleCovered_join cover_22 cover_23)) (circleCovered_join (circleCovered_join cover_24 cover_25) (circleCovered_join cover_26 (circleCovered_join cover_27 cover_28)))) (circleCovered_join (circleCovered_join (circleCovered_join cover_29 cover_30) (circleCovered_join cover_31 (circleCovered_join cover_32 cover_33))) (circleCovered_join (circleCovered_join cover_34 cover_35) (circleCovered_join cover_36 (circleCovered_join cover_37 cover_38)))))
