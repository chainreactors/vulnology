SELECT a.owner FROM account AS a
JOIN ledger AS l ON a.id = l.account
JOIN account AS b ON b.id = l.account
WHERE EXISTS (SELECT v.id FROM ledger AS v WHERE v.id = l.id)
  AND EXISTS (SELECT c.id FROM account AS c WHERE c.id = a.id);
