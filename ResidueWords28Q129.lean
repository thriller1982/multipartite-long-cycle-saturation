import ResidueNames28

namespace LongCyclePartite.TwinTransfer.ResidueGap.Concrete28

theorem q12_12 : qGoal base v12 e12 :=
  qIndexed_sound base (p:=[v12, v13, v17, v16, v18, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v27, v24, v26, v22, v20, v21, v25, v9])
    (q:=[e15, e18, e21, e22, e19, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e32, e35, e34, e31, e28, e27, e30, e36]) (by decide)

theorem q12_13 : qGoal base v12 e13 :=
  qIndexed_sound base (p:=[v12, v14, v18, v16, v17, v13, v9, v25, v21, v20, v22, v26, v24, v27, v23, v19, v15, v11, v4, v6, v8, v5, v0, v1, v2, v3, v10])
    (q:=[e16, e19, e22, e21, e18, e12, e36, e30, e27, e28, e31, e34, e35, e32, e26, e20, e14, e41, e3, e5, e7, e8, e0, e1, e2, e40]) (by decide)

theorem q12_14 : qGoal base v12 e14 :=
  qIndexed_sound base (p:=[v12, v15, v19, v23, v27, v24, v26, v22, v20, v21, v25, v9, v13, v17, v16, v18, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11])
    (q:=[e17, e20, e26, e32, e35, e34, e31, e28, e27, e30, e36, e12, e18, e21, e22, e19, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41]) (by decide)

theorem q12_15 : qGoal base v12 e15 :=
  qIndexed_sound base (p:=[v12, v14, v10, v3, v2, v1, v0, v5, v8, v6, v4, v11, v15, v19, v23, v20, v21, v17, v16, v18, v22, v26, v24, v25, v9, v13])
    (q:=[e16, e13, e40, e2, e1, e0, e8, e7, e5, e3, e41, e14, e20, e26, e29, e27, e24, e21, e22, e25, e31, e34, e33, e36, e12]) (by decide)

end LongCyclePartite.TwinTransfer.ResidueGap.Concrete28
