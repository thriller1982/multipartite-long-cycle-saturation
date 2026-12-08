import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q10_4 : qGoal base v10 e4 :=
  qIndexed_sound base (p:=[v10, v3, v2, v7, v4, v11, v26, v22, v20, v21, v25, v24, v27, v23, v19, v15, v12, v14, v18, v16, v17, v13, v9, v0, v1, v6, v8, v5])
    (q:=[e40, e2, e10, e6, e41, e37, e31, e28, e27, e30, e33, e35, e32, e26, e20, e17, e16, e19, e22, e21, e18, e12, e39, e0, e9, e5, e7]) (by decide)

theorem q10_5 : qGoal base v10 e5 :=
  qIndexed_sound base (p:=[v10, v3, v8, v5, v7, v2, v1, v0, v9, v13, v17, v16, v18, v14, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v6])
    (q:=[e40, e11, e7, e4, e10, e1, e0, e39, e12, e18, e21, e22, e19, e16, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e3]) (by decide)

theorem q10_6 : qGoal base v10 e6 :=
  qIndexed_sound base (p:=[v10, v3, v2, v1, v0, v9, v13, v17, v16, v18, v14, v12, v15, v19, v23, v27, v24, v25, v21, v20, v22, v26, v11, v4, v6, v8, v5, v7])
    (q:=[e40, e2, e1, e0, e39, e12, e18, e21, e22, e19, e16, e17, e20, e26, e32, e35, e33, e30, e27, e28, e31, e37, e41, e3, e5, e7, e4]) (by decide)

theorem q10_7 : qGoal base v10 e7 :=
  qIndexed_sound base (p:=[v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v1, v0, v5, v7, v2, v3, v8])
    (q:=[e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e9, e0, e8, e4, e10, e2, e11]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
