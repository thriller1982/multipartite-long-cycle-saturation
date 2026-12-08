import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q3_2 : qGoal base v3 e2 :=
  qIndexed_sound base (p:=[v3, v10, v14, v12, v13, v9, v25, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2])
    (q:=[e40, e13, e16, e15, e12, e36, e33, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1]) (by decide)

theorem q3_3 : qGoal base v3 e3 :=
  qIndexed_sound base (p:=[v3, v2, v7, v5, v8, v6, v1, v0, v9, v13, v12, v14, v10, v27, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4])
    (q:=[e2, e10, e4, e7, e5, e9, e0, e39, e12, e15, e16, e13, e38, e35, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41]) (by decide)

theorem q3_4 : qGoal base v3 e4 :=
  qIndexed_sound base (p:=[v3, v10, v14, v18, v16, v17, v21, v25, v24, v27, v23, v20, v22, v26, v11, v15, v12, v13, v9, v0, v1, v2, v7, v4, v6, v8, v5])
    (q:=[e40, e13, e19, e22, e21, e24, e30, e33, e35, e32, e29, e28, e31, e37, e14, e17, e15, e12, e39, e0, e1, e10, e6, e3, e5, e7]) (by decide)

theorem q3_5 : qGoal base v3 e5 :=
  qIndexed_sound base (p:=[v3, v8, v5, v7, v2, v1, v0, v9, v13, v12, v14, v10, v27, v24, v26, v22, v18, v16, v17, v21, v20, v23, v19, v15, v11, v4, v6])
    (q:=[e11, e7, e4, e10, e1, e0, e39, e12, e15, e16, e13, e38, e35, e34, e31, e25, e22, e21, e24, e27, e29, e26, e20, e14, e41, e3]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
