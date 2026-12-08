import ResidueNames18

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete18

theorem q5_13 : qGoal base v5 e13 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v2, v1, v0, v9, v14, v16, v11, v12, v17, v15, v10])
    (q:=[e4, e6, e3, e5, e11, e2, e1, e0, e24, e20, e16, e22, e14, e23, e17, e21]) (by decide)

theorem q5_14 : qGoal base v5 e14 :=
  qIndexed_sound base (p:=[v5, v7, v4, v13, v15, v10, v9, v0, v1, v6, v8, v3, v12, v17, v14, v16, v11])
    (q:=[e4, e6, e26, e15, e21, e12, e24, e0, e9, e5, e11, e25, e23, e19, e16, e22]) (by decide)

theorem q5_15 : qGoal base v5 e15 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v2, v1, v0, v9, v10, v11, v12, v17, v14, v16, v13])
    (q:=[e4, e6, e3, e5, e11, e2, e1, e0, e24, e12, e13, e14, e23, e19, e16, e18]) (by decide)

theorem q5_16 : qGoal base v5 e16 :=
  qIndexed_sound base (p:=[v5, v7, v4, v6, v8, v3, v2, v1, v0, v9, v10, v11, v16, v13, v15, v17, v14])
    (q:=[e4, e6, e3, e5, e11, e2, e1, e0, e24, e12, e13, e22, e18, e15, e17, e19]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete18
