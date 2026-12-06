SELECT a.owner FROM account AS a
WHERE EXISTS (SELECT l.id FROM ledger AS l WHERE l.account = a.id);
