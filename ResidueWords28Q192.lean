import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q18_12 : qGoal base v18 e12 :=
  qIndexed_sound base (p:=[v18, v16, v17, v13, v12, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v27, v24, v26, v22, v20, v21, v25, v9])
    (q:=[e22, e21, e18, e15, e16, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e32, e35, e34, e31, e28, e27, e30, e36]) (by decide)

theorem q18_13 : qGoal base v18 e13 :=
  qIndexed_sound base (p:=[v18, v14, v12, v13, v9, v0, v1, v2, v3, v8, v5, v7, v4, v11, v15, v19, v16, v17, v21, v25, v24, v26, v22, v20, v23, v27, v10])
    (q:=[e19, e16, e15, e12, e39, e0, e1, e2, e11, e7, e4, e6, e41, e14, e20, e23, e21, e24, e30, e33, e34, e31, e28, e29, e32, e38]) (by decide)

theorem q18_14 : qGoal base v18 e14 :=
  qIndexed_sound base (p:=[v18, v16, v17, v13, v9, v25, v21, v20, v22, v26, v24, v27, v23, v19, v15, v12, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11])
    (q:=[e22, e21, e18, e12, e36, e30, e27, e28, e31, e34, e35, e32, e26, e20, e17, e16, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41]) (by decide)

theorem q18_15 : qGoal base v18 e15 :=
  qIndexed_sound base (p:=[v18, v16, v17, v13, v9, v25, v21, v20, v22, v26, v24, v27, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10, v14, v12])
    (q:=[e22, e21, e18, e12, e36, e30, e27, e28, e31, e34, e35, e32, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1, e2, e40, e13, e16]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
