SELECT l.amount FROM ledger AS l
JOIN account AS a ON a.id = l.account
WHERE EXISTS (SELECT v.id FROM ledger AS v WHERE v.id = l.id);
