SELECT a.owner FROM account AS a
JOIN ledger AS l ON a.id = l.account;
